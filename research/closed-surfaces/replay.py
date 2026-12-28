"""Run a separate C++ physical-cube oracle on all published candidates."""
from fractions import Fraction
from pathlib import Path
import json
import subprocess
import sys

from surfaces import audit, meshes


def run(binary):
    expected = {}
    lines = []
    for file in ("witnesses.json","continuous.json","joint.json"):
        for name,cases in json.loads(Path(file).read_text()).items():
            n,arcs,_ = audit(meshes()[name])
            for label,c in cases.items():
                tag = name+"-"+label
                v = c["weights"]
                assert len(arcs)==len(v)
                lines.append(f"{tag} {n} {len(v)} {c['radius']}")
                load = [0]*n
                for (i,j),w in zip(arcs,v):
                    lines.append(f"{i} {j} {w}")
                    load[i] += w*w
                    load[j] += w*w
                expected[tag] = (1<<(2*n), c["radius"], sum(a*a for a in v),
                                 max(load), Fraction(c["score"]))
    data = subprocess.check_output([binary],input="\n".join(lines)+"\n",text=True)
    print("case vertices radius S D contacts score")
    for row in data.splitlines():
        tag,*values = row.split()
        N,R,S,D,hits = map(int,values)
        score = Fraction(8*D*R*R,S*S)
        assert (N,R,S,D,score)==expected.pop(tag)
        print(row,score)
    assert not expected


if __name__ == "__main__":
    run(sys.argv[1])
