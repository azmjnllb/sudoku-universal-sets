"""Compare all files with SHA256SUMS."""
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
rows = (root / 'SHA256SUMS').read_text(encoding='utf8').splitlines()
for row in rows:
    digest, name = row.split('  ', 1)
    if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
        raise SystemExit('FAIL: changed file ' + name)
print('PASS SHA-256', len(rows), 'files')
