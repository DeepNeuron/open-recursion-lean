"""Independent switch check. Enumerate tree-normalized labels and propagate
actual signed actions around the group, without solving linear equations."""
from itertools import product
import json
from groups import lifts


def brute(n,gens):
    # Normalize the same rooted tree to zero to compare sets literally.
    remaining = set(range(1,n))
    order = [0]
    free = []
    for i in order:
        for j,g in enumerate(gens):
            if g[i] in remaining:
                order.append(g[i])
                remaining.remove(g[i])
            else:
                free.append((j,i))
    assert not remaining
    # Permutations as concrete actions, masks for the signs on input bits.
    base = tuple(range(n))
    nodes = [base]
    ids = {base:0}
    transitions = []
    tables = {}
    full = (1<<n)-1
    for p in nodes:
        for j,g in enumerate(gens):
            nxt = tuple(g[k] for k in p)
            if nxt not in ids:
                ids[nxt] = len(nodes)
                nodes.append(nxt)
            transitions.append((ids[p],j,ids[nxt]))
        tables[ids[p]] = [sum(((bits>>k)&1)<<a for a,k in enumerate(p))
                          for bits in range(1<<n)]

    def consistent(labels,output):
        seen = {0:0}
        for i,j,k in transitions:
            mask = labels[j] if output else tables[i][labels[j]]
            v = seen[i]^mask
            if not output and v&1:
                v ^= full
            if k in seen and seen[k]!=v:
                return False
            seen[k] = v
        return True

    choices = [z for z in product([0,1],repeat=len(gens)) if consistent(z,True)]
    out = set()
    for selection in range(1<<len(free)):
        masks = [0]*len(gens)
        for a,(j,i) in enumerate(free):
            if selection>>a&1:
                masks[j] |= 1<<i
        if consistent(masks,False):
            for z in choices:
                out.add(tuple(tuple(((v>>i)^v)&1 for i in range(n))+(b,)
                              for v,b in zip(masks,z)))
    return out


if __name__=='__main__':
    with open('transitive.json') as f:
        for label,row in json.load(f).items():
            n = int(label)
            count = 0
            for item in row['groups']:
                gens = tuple(map(tuple,item['generators']))
                found = brute(n,gens)
                assert found==set(lifts(n,gens))
                count += len(found)
            print(n,'sites, matching lifts',count)
