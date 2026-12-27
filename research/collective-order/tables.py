"""Link the computed rational spectra and the Lean tables."""
from pathlib import Path
import json
import sys


def block():
    t = json.loads(Path('transitive.json').read_text())
    c = json.loads(Path('contact-ratios.json').read_text())
    out = []
    for name,ratios in [('seven',t['7']['energy']),('eight',t['8']['energy']),
                        ('evenPart',c['even']),('oddPart',c['odd'])]:
        values = ', '.join(f'({a},{b})' for a,b in ratios)
        out.append(f'def {name} : List (ℕ × ℕ) :=\n  [{values}]')
    return '\n\n'.join(out)


if __name__=='__main__':
    if '--print' in sys.argv:
        print(block())
    else:
        assert block() in Path('../../math/OpenRecursionMath/Collective.lean').read_text()
        print('All four ratio tables match Lean.')
