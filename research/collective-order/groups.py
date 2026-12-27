"""Minimal transitive permutation groups and signed lifts (orders seven and eight)."""
from itertools import product, combinations


def compose(p,q):
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def sylow(n):
    if n==1:
        return [(0,)]
    half = sylow(n//2)
    return [tuple(2*p[i//2]+((i%2)^s[i//2]) for i in range(n))
            for p in half for s in product([0,1],repeat=n//2)]


def closure(n,gens):
    words = {tuple(range(n)):()}
    todo = list(words)
    for h in todo:
        for j,g in enumerate(gens):
            t = compose(g,h)
            if t not in words:
                words[t] = (j,)+words[h]
                todo.append(t)
    return words


def minimal():
    G = sylow(8)
    assert len(set(G))==128
    start = frozenset([tuple(range(8))])
    found = {start:()}
    todo = [start]
    trans = []
    for H in todo:
        if len({h[0] for h in H})==8:
            trans.append(H)
            continue
        left = set(G)-H
        while left:
            g = min(left)
            left -= {compose(h,g) for h in H}
            gens = found[H]+(g,)
            larger = frozenset(closure(8,gens))
            if larger not in found:
                found[larger] = gens
                todo.append(larger)
    return [(H,found[H]) for H in trans if not any(K<H for K in trans)]


def reps():
    chosen = []
    skip = set()
    G = sylow(8)
    for H,gens in minimal():
        if H in skip:
            continue
        chosen.append(gens)
        for p in G:
            skip.add(frozenset(compose(compose(p,h),inverse(p)) for h in H))
    return chosen



def solutions(width, equations):
    pivots = {}
    for r in equations:
        while r:
            i = r.bit_length()-1
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    out = [0]
    for i in range(width):
        if i in pivots:
            out = [x|(((x&pivots[i]).bit_count()%2)<<i) for x in out]
        else:
            out += [x|(1<<i) for x in out]
    assert all((x&r).bit_count()%2==0 for x in out for r in equations)
    return out


def lifts(n,gens):
    # Variables are n input switches and one output switch per generator.
    # Normalize a spanning tree of the action by switching the site basis.
    width = (n+1)*len(gens)
    bits = [[1<<(j*(n+1)+i) for i in range(n+1)] for j in range(len(gens))]
    tree = [0]
    eq = []
    for i in tree:
        for j,g in enumerate(gens):
            if g[i] not in tree:
                eq.append(bits[j][i])
                tree.append(g[i])
    assert len(tree)==n
    words = closure(n,gens)
    def act(p,a,h):
        return tuple(h[i]^a[p[i]] for i in range(n))+(h[n]^a[n],)
    switches = {}
    for p,word in words.items():
        if not word:
            switches[p] = (0,)*(n+1)
        else:
            j = word[0]
            q = compose(inverse(gens[j]),p)
            switches[p] = act(q,bits[j],switches[q])
    for p in words:
        for j,g in enumerate(gens):
            lhs = act(p,bits[j],switches[p])
            rhs = switches[compose(g,p)]
            eq.extend(lhs[i]^rhs[i]^lhs[0]^rhs[0] for i in range(1,n))
            eq.append(lhs[n]^rhs[n])
    # A uniform input flip on a generator acts trivially on pairs.
    seen = set()
    for x in solutions(width,eq):
        raw = [tuple(int(bool(x&b)) for b in row) for row in bits]
        code = tuple(tuple(a^row[0] for a in row[:n])+(row[n],) for row in raw)
        if code not in seen:
            seen.add(code)
            yield code


def classes(n,gens,signs):
    # A generator sends edge ij to g(i)g(j), with the indicated sign.
    left = set(combinations(range(n),2))
    out = []
    while left:
        e = min(left)
        seen = {e:1}
        todo = [e]
        ok = True
        for i,j in todo:
            for g,s in zip(gens,signs):
                f = tuple(sorted([g[i],g[j]]))
                t = seen[(i,j)]*(-1)**(s[i]^s[j]^s[n])
                if f in seen:
                    ok &= t==seen[f]
                else:
                    todo.append(f)
                    seen[f] = t
        left -= seen.keys()
        if ok:
            out.append(seen)
    return out


def actions(n):
    return [((1,2,3,4,5,6,0),)] if n==7 else reps()


if __name__=='__main__':
    from collections import Counter
    for n in (7,8):
        for gens in actions(n):
            print(n,len(closure(n,gens)),len(gens),Counter(len(classes(n,gens,s)) for s in lifts(n,gens)))
