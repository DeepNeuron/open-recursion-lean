'use strict';
// Exact sign-cube stress tests. Run with Node.js. No dependencies.
// Small Fourier coefficients and matrices are integers. Rational vertex
// search uses fraction-free BigInt arithmetic, followed by a raw edge test.
function run() {
 const ck=(ok,m)=>{if(!ok)throw Error(m)};
 const range=n=>Array.from({length:n},(_,i)=>i);
 const sum=a=>a.reduce((s,t)=>s+t,0);
 const wt=x=>x?1+wt(x&(x-1)):0;
 const chi=(x,s)=>wt(x&s)%2?-1:1;
 const dot=(a,b)=>sum(a.map((v,i)=>v*b[i]));
 const sets=a=>range(2**a.length).slice(1).map(i=>a.filter((v,j)=>i>>j&1));
 const gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
 const normalize=row=>{let g=row.reduce(gcd,0n);return g>1n?row.map(x=>x/g):row};
 function elim(rows,n) {
   let b=rows.map(row=>row.map(BigInt)), piv=[];
   for(let j=0;j<n;j++){
     let k=piv.length, i=b.findIndex((r,l)=>l>=k&&r[j]!==0n);
     if(i<0)continue;
     [b[i],b[k]]=[b[k],b[i]];
     for(let l=0;l<b.length;l++)if(l!==k&&b[l][j]){
       let v=b[l][j],w=b[k][j];
       b[l]=normalize(b[l].map((x,q)=>x*w-b[k][q]*v));
     }
     piv.push(j);
   }
   return {piv,b,free:range(n).filter(i=>!piv.includes(i))};
 }
 // Build full-rank constraints at the coefficient box by walking
 // along successively smaller faces, without choosing a step scale.
 function vertex(rows,n) {
   let r=rows.slice(), a=Array(n).fill(0n),den=1n;
   for(let i=0;i<=n;i++){
     let {piv,b,free}=elim(r,n);
     if(!free.length)return [a,den];
     let j=free[0],dir=Array(n).fill(0n);
     dir[j]=piv.reduce((v,c,k)=>v*b[k][c],1n);
     piv.forEach((c,k)=>dir[c]=-b[k][j]*dir[j]/b[k][c]);
     let p=-1n,q=1n,hit;
     dir.forEach((z,c)=>{
       if(!z)return;
       let u=z>0n?den-a[c]:den+a[c],v=z>0n?z:-z;
       if(p<0n||p*v>u*q){p=u;q=v;hit=c}
     });
     a=a.map((z,c)=>z*q+dir[c]*p);den*=q;
     let g=a.reduce(gcd,den);den/=g;a=a.map(z=>z/g);
     r.push(range(n).map(c=>Number(c===hit)));
   }
   throw Error('vertex walk');
 }
 function raw(v) {
   let N=BigInt(v.length),s=v.reduce((a,x)=>a+x,0n);
   let B=N*v.reduce((a,x)=>a+x*x,0n)-s*s;
   let E=0n;
   for(let bit=1;bit<v.length;bit*=2){
     let e=v.reduce((a,x,i)=>a+(x-v[i^bit])**2n,0n);if(e>E)E=e;
   }
   return {B,E};
 }
 let out={survivors:{},bools:0,uniqueRejected:0,contactPointsRejected:0,topOnly:0,bottomOnly:0,both:0,quadratics:0,matrixTests:0,rankFailures:0,rankEqualities:0,
         zeroIncidenceFailures:0,verifiedSteps:0,controlTests:0,contactFailures:0,
         mixedParityFalseBound:0,quarticTables:0};
 function instance(n,d,coeff,control=false,cubic=false) {
   let cube=range(1<<n),bits=range(n),masks=cube.filter(s=>s&&wt(s)<=d);
   let F=cube.map(x=>sum(masks.map(s=>chi(x,s)*coeff[s])));
   let D=Math.max(...F.map(Math.abs)),C=cube.filter(x=>Math.abs(F[x])===D);
   let derivative=bits.map(i=>F.map((v,x)=>v-F[x^(1<<i)]));
   let edge=derivative.map(v=>dot(v,v)),max=Math.max(...edge);
   let A=bits.filter(i=>edge[i]===max);
   // Common factor 4*2^n*D^2 for both variance and maximum influence.
   let M=max, V=4*dot(F,F); ck(sum(F)===0,'mean');
   let K=raw(F.map(BigInt));
   function test(fam) {
     let EV=C.map(x=>fam.map(s=>chi(x,s)));
     let DR=A.map(i=>fam.map(s=>sum(cube.map(x=>derivative[i][x]*(chi(x,s)-chi(x^(1<<i),s))))));
     let diff=mat=>mat.slice(1).map(r=>r.map((v,i)=>v-mat[0][i]));
     let rows=[...diff(EV),...diff(DR)];
     let k=elim(rows,fam.length).free.length;
     let delta=Math.max(...A.map(i=>fam.filter(s=>s>>i&1).length));
     let fail=k>0&&2*M*k>=V*delta;
     if(control){out.controlTests++;ck(!fail,'known minimizer');return false}
     out.matrixTests++; if(!fail)return false;
     out.rankFailures++; if(2*M*k===V*delta)out.rankEqualities++;
     if(!delta)out.zeroIncidenceFailures++;
     let [a,den]=vertex(rows,fam.length);
     ck(a.every(z=>z<=den&&z>=-den)&&a.filter(z=>z===den||z===-den).length>=k,'vertex');
     let H=cube.map(x=>a.reduce((v,z,j)=>v+z*BigInt(chi(x,fam[j])-chi(C[0],fam[j])),0n));
     ck(C.every(x=>H[x]===0n),'contact preservation');
     // Do not use predicted variance, common slopes or active indices here.
     for(let z=1n;z<=1n<<40n;z*=2n)for(let side of [1n,-1n]){
       let T=F.map((v,x)=>z*BigInt(v)+side*H[x]);
       if(T.some(x=>x>z*BigInt(D)||x< -z*BigInt(D)))continue;
       let R=raw(T);
       if(R.B>0n&&R.E*z*z*K.B*K.B<K.E*R.B*R.B){out.verifiedSteps++;return true}
     }
     throw Error('no direct descent');
   }

   if(control){
     if(n<=4&&d===1)sets(masks).forEach(test);
     else {for(let j=1;j<=d;j++)test(masks.filter(s=>wt(s)===j));test(masks)}
     if(n===5&&d===5){
       let wrong=(sum(masks.map(s=>2*d-wt(s)))-2*d*(A.length-1))/d;
       ck(wrong>=C.length,'mixed parity guard');
       out.mixedParityFalseBound=Math.round(wrong);
     }
     return;
   }
   if(cubic){
     for(const levels of [[1],[2],[3],[1,3]]){
       const family=masks.filter(s=>levels.includes(wt(s)));
       const rhs=sum(family.map(s=>2*d-wt(s)))+2*d*(+(levels[0]%2===0)-(A.length-1)*(+levels.includes(d)));
       const hit=C.length*d<=rhs;
       const failed=test(family);
       const key=levels.join(',');
       const counts=out.byLevel[key]??={tested:0,contact:0,rank:0};
       counts.tested++; if(hit)counts.contact++; if(failed)counts.rank++;
       if(hit)ck(failed,'missed consequence '+levels);
     }
     return;
   }
   const oldCount=out.rankFailures;out.quadratics++;
   let odd=masks.filter(s=>wt(s)===1),even=masks.filter(s=>wt(s)===2);
   let failed=[test(odd),test(even)], cf=[];
   for(let l=1;l<=2;l++){
     let rhs=(2*d-l)*(l===1?odd:even).length+2*d*(l===2?2-A.length:0);
     if(C.length*d<=rhs){cf.push(l);out.contactFailures++;ck(failed[l-1],'missing contact rejection')}
   }
   test(masks); for(let sub of sets(even))if(sub.length<even.length)test(sub);
   if(C.length===cube.length)out.bools++;
   if(oldCount!==out.rankFailures)out.uniqueRejected++;
   else {
     let key=[C.length,coeff.filter(Boolean).length,A.length].join("-");
     out.survivors[key]=(out.survivors[key]||0)+1;
   }
   if(cf.length){out.contactPointsRejected++;out[cf.length===2?"both":cf[0]===1?"bottomOnly":"topOnly"]++}
 }
 for(let n=1;n<=5;n++){
   for(let k=1;k<=n;k++)instance(n,1,range(1<<n).map(s=>+(wt(s)===1&&s<1<<k)),true);
   instance(n,n,range(1<<n).map(s=>+(s===(1<<n)-1)),true);
 }
 let masks=range(16).filter(s=>wt(s)===2);
 for(let j=0;j<729;j++){
   let coeff=range(16).map(()=>0);
   masks.forEach((s,i)=>coeff[s]=Math.floor(j/3**i)%3-1);
   if(coeff.find(x=>x)!==1)continue;
   instance(4,2,coeff);
 }
 // Independent vertex enumeration for each denominator up to 16.
 let y=range(256),F=y.map(x=>chi(x,3)+chi(x,12)+chi(x,48)+chi(x,192));
 let H=y.map(x=>chi(x,9)-chi(x,6));
 ck(F.filter(v=>v*v===16).length===32,'eight-bit contacts');
 for(let b=1;b<=16;b++)for(let a=-b;a<=b;a++){
   let G=F.map((v,x)=>b*v+a*H[x]);
   ck(G.every((v,x)=>Math.abs(v)<=4*b&&(Math.abs(F[x])!==4||v===b*F[x])),'bounds');
   ck(sum(G)===0&&dot(G,G)===256*(4*b*b+2*a*a),'variance');
   for(let i=0;i<8;i++){
     let e=y.map(x=>G[x]-G[x^(1<<i)]);
     ck(dot(e,e)===1024*(b*b+(i<4?a*a:0)),'influence');
   }
   out.quarticTables++;
 }
 ck(out.quadratics===364&&out.matrixTests===23660&&out.rankFailures===13098
    &&out.rankFailures===out.verifiedSteps&&out.rankEqualities===542
    &&out.zeroIncidenceFailures===952&&out.uniqueRejected===346&&out.bools===18
    &&out.contactPointsRejected===292&&out.controlTests===117
    &&out.mixedParityFalseBound===38&&out.quarticTables===288,'coverage');
 const quadratic=out;
 out={byLevel:{},matrixTests:0,rankFailures:0,rankEqualities:0,zeroIncidenceFailures:0,verifiedSteps:0};
 // All four-bit cubics up to sign, then every code divisible by 97 on five bits.
 for(const n of [4,5]){
   const m=range(1<<n).filter(s=>wt(s)===3);
   for(let code=0;code<3**m.length;code+=n===4?1:97){
     const v=range(1<<n).map(()=>0);
     m.forEach((s,i)=>v[s]=Math.floor(code/3**i)%3-1);
     if(v.find(a=>a)===1)instance(n,3,v,false,true);
   }
 }
 ck(out.matrixTests===1376&&out.verifiedSteps===1289&&out.rankFailures===1289
     &&out.byLevel['1,3'].contact===337,'cubic checks');
 return {quadratic,cubic:out};
}
console.log(JSON.stringify(run(),null,2));
