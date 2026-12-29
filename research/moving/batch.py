"""Generate and batch the cone hints, with a single check theorem per batch."""
from generate import *
def pack_all():
    paths=all_images()
    return [build(i,SEEDS[i],paths) for i in range(53,638)]
def emit(L):
    ranges=[]
    a=53
    raw=''
    for i,p in enumerate(L,53):
        if raw and len(raw)+len(p)>460000:
            ranges.append((a,i,raw))
            a,raw=i,''
        raw+=('|' if raw else '')+p
    ranges.append((a,638,raw))
    base=OUT.parent
    header='import OpenRecursionMath.MoveSupport\n'
    proof='namespace OpenRecursion.Math.Move\ntheorem checked : LocalTest := by\n  intro s hs x b hx imp\n'
    for k,(a,b,raw) in enumerate(ranges):
        print(k,a,b,len(raw))
        (OUT/f'batch{k}.txt').write_text(raw)
        header+=f'import OpenRecursionMath.MoveCheck{k}\n'
        proof+=f'  by_cases h : s.val < {b}\n  · exact upgrade{k} s (by omega) h hx imp\n'
        s=(base/'GlueCheck0.lean').read_text().replace('Glue','Move').replace('batch0',f'batch{k}').replace('upgrade0',f'upgrade{k}').replace('2 ≤ s.val',f'{a} ≤ s.val').replace('s.val < 6',f's.val < {b}').replace('s.val-2',f's.val-{a}')
        (base/f'MoveCheck{k}.lean').write_text(s)
    (base/'MoveChecked.lean').write_text(header+proof+'  omega\nend OpenRecursion.Math.Move\n')
if __name__=='__main__':emit(pack_all())
