"""Run all checks. Usage: python verify.py [--no-lean]   Exits with an error at the first failure."""
import subprocess, sys, time
from pathlib import Path

root = Path(__file__).resolve().parent
steps = ['integrity.py', 'checks/check_small.py', 'checks/check_c2.py',
         'checks/check_c1_upper.py', 'checks/lower_bound.py', 'lean/verify.py']
if sys.argv[1:] not in ([], ['--no-lean']):
    raise SystemExit(__doc__)
if sys.argv[1:]:
    steps.pop()
for s in steps:
    print('==', s, flush=True)
    t = time.time()
    if subprocess.run([sys.executable, '-B', '-X', 'utf8', str(root / s)], cwd=root).returncode:
        raise SystemExit('FAILED at ' + s)
    print(f'   ({time.time() - t:.0f} s)', flush=True)
print('PASS ALL' if not sys.argv[1:] else 'PASS (Lean not run)')
