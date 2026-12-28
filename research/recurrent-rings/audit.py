"""Independent standard-library verifier for the listed representatives."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import sys


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction,row))
        for i in range(16):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [z/v[i] for z in v]
                break
            v = [z-v[i]*w for z,w in zip(v,basis[i])]
    return len(basis)


def ticket(row):
    *coef,c,r = row['point']
    assert len(coef)==15 and r>0
    field,contacts = [],[]
    for x in range(64):
        mon = [1-2*(((x>>i)^(x>>j))&1) for i in range(6) for j in range(i+1,6)]
        y = c+sum(k*z for k,z in zip(coef,mon))
        field.append(y)
        assert abs(y)<=r
        if abs(y)==r:
            contacts.append(mon+[1])
    assert rank(contacts)==16
    assert sum(field)==64*c
    loads = []
    for i in range(6):
        d = sum((field[x]-field[x^(1<<i)])**2 for x in range(64))
        assert d%256==0
        loads.append(d//256)
    loads.sort()
    energy = sum(k*k for k in coef)
    assert sum(loads)==2*energy
    assert sum((y-c)**2 for y in field)==64*energy
    fees = [isqrt(d*10**6)+int(isqrt(d*10**6)**2!=d*10**6) for d in loads]
    assert sum(fees)<=3000*r
    return f"⟨{r}, {loads}, {fees}⟩"


def table():
    with open('vertices.jsonl') as f:
        rows = [json.loads(line) for line in f]
    assert len(rows)==26 and sum(r['size'] for r in rows)==323112
    return '  ['+',\n   '.join(map(ticket,rows))+']'


if __name__=="__main__":
    block = table()
    if '--print' in sys.argv:
        print(block)
    else:
        lean = Path('../../math/OpenRecursionMath/Recurrent.lean').read_text()
        assert 'def catalogue : List Ticket :=\n'+block+'\n' in lean
        print("26 full-rank active sets, 64 inputs each. Lean table matches flip loads.")
