'use strict';
// Cross-check the paper's literal table by operations on signed graphs and
// direct differences at the 16 vertices. No Fourier rank routine is called.
function verify(){
 const rows=[
 ['+00000',6,null],
 ['++0000',24,'000+00',1,0,1,0],
 ['+0000+',6,'00-+00',0,0,2,1],
 ['++0+00',16,'00+0-0',0,0,2,1],
 ['+++000',16,'000+00',1,0,1,0],
 ['++00+0',48,'000+00',1,0,1,1],
 ['++++00',96,'+00000',1,1,1,1],
 ['++00++',12,'000+00',1,0,1,1],
 ['++00+-',12,null],
 ['+++++0',48,'+00000',1,1,1,1],
 ['++++-0',48,'0-+00-',-1,0,3,2],
 ['++++++',8,'00++00',2,1,2,1],
 ['+++++-',24,'+0000-',0,1,2,1]];
 const printed=[["++0000","2","2","2","000+00","1","0","1","0"],["+0000+","2","2","1","00-+00","0","0","2","1"],["++0+00","3","3","2","00+0-0","0","0","2","1"],["+++000","3","3","3","000+00","1","0","1","0"],["++00+0","3","3","2","000+00","1","0","1","1"],["++++00","4","4","3","+00000","1","1","1","1"],["++00++","4","4","2","000+00","1","0","1","1"],["+++++0","5","5","3","+00000","1","1","1","1"],["++++-0","3","5","3","0-+00-","-1","0","3","2"],["++++++","6","6","3","00++00","2","1","2","1"],["+++++-","4","6","3","+0000-","0","1","2","1"]];
 for(let [f,D,m,r,g,c,b,w,u] of printed){
   let row=rows.find(t=>t[0]===f);
   if(!row||JSON.stringify(row.slice(2))!==JSON.stringify([g,+c,+b,+w,+u]))throw Error('manuscript: '+f)
 }
 const check=(v,msg)=>{if(!v)throw Error(msg)};
 const all=new Set(), edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
 const signs=[-1,1],inputs=[];
 for(const a of signs)for(const b of signs)for(const c of signs)for(const d of signs)inputs.push([a,b,c,d]);
 function perms(xs){return xs.length===0?[[]]:xs.flatMap(x=>perms(xs.filter(t=>x!==t)).map(p=>[x,...p]))}
 const parse=s=>[...s].map(c=>({'+':1,'0':0,'-':-1})[c]);
 const values=s=>inputs.map(([a,b,c,d])=>{
   const [j,k,l,m,n,p]=parse(s);
   return j*a*b+k*a*c+l*a*d+m*b*c+n*b*d+p*c*d;
 });
 const sum=xs=>xs.reduce((a,b)=>a+b,0);
 const diff=(xs,i)=>xs.map((x,j)=>x-xs[j^(8>>i)]);
 const dot=(xs,ys)=>sum(xs.map((v,i)=>v*ys[i]));
 let accepted=0, rejected=0;
 for(const [s,size,g,c,b,w,u] of rows){
   const orbit=new Set(), signsOfEdges=parse(s);
   for(const p of perms([0,1,2,3]))for(const x of inputs)for(const sign of signs){
     let tr=[0,0,0,0,0,0];
     edges.forEach(([i,j],k)=>{
       const l=edges.findIndex(pair=>pair.includes(p[i])&&pair.includes(p[j]));
       tr[l]=sign*x[i]*x[j]*signsOfEdges[k];
     });
     orbit.add(tr.join(','));
   }
   check(orbit.size===size*2,s+' orbit size');
   for(const f of orbit){check(!all.has(f),s+' overlap');all.add(f)}
   const F=values(s),D=Math.max(...F.map(Math.abs));
   const E=[0,1,2,3].map(i=>dot(diff(F,i),diff(F,i))/64);
   const m=dot(F,F)/16, r=Math.max(...E);
   if(g)check(printed.some(t=>t[0]===s&&+t[1]===D&&+t[2]===m&&+t[3]===r),'printed constants');
   if(!g){
     check(F.every(t=>Math.abs(t)===D)&&E.every(t=>!t||t===r),s+' extremum');
     accepted+=size; continue;
   }
   const G=values(g);
   check(G.every((t,i)=>Math.abs(F[i])!==D||t===c),s+' contact');
   let max=0;
   E.forEach((v,i)=>{
     if(v!==r)return;
     check(dot(diff(F,i),diff(G,i))===64*b,s+' slope');
     max=Math.max(max,dot(diff(G,i),diff(G,i))/64);
   });
   check(max===u&&dot(G,G)===w*16&&sum(G)===0&&m*u<=2*r*w,s+' curvature');
   rejected+=size;
 }
 check(all.size===728&&accepted===18&&rejected===346,'exhaustion');
 return {representatives:rows.length,signedForms:all.size,accepted,rejected}
}
console.log(JSON.stringify(verify()));