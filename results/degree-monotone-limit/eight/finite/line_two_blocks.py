"""Run the construction and all-insertion verifier for three row counts."""
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
verify = run_path(str(root / 'small_witnesses.py'))['verify']
total = 0
for v in (1, 2, 3):
    n = 130 + 7*v
    total += verify(n, (10*n+2)//7, (1, 2, 2, 2, v, 0, 1))
if total != 30319:
    raise ValueError('coverage', total)
print(total, 'verified insertions')
