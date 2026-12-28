"""Rebuild all Lean modules in an empty temporary directory and check the axioms used.

Usage: python lean/verify.py    Needs Lean 4.36.0 (elan reads lean-toolchain). No Mathlib.
Modules whose imports are finished are built in parallel, at most two at a time.
Fails on any error, on `sorry`, and on any axiom other than the three standard ones.
"""
import concurrent.futures as cf
import os, re, subprocess, sys, time
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED = ['Gen.' + x for x in ('c2 c1 rinne c1gen c1two main_C2 main_C1 main_C1_two '
                                 "main_C1_two'").split()]


def fail(text):
    raise SystemExit('FAIL: ' + text)


def main():
    env = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
    try:
        v = subprocess.run(['lean', '--version'], env=env, capture_output=True, text=True, encoding='utf8')
    except FileNotFoundError:
        fail('lean not found. Install elan from https://github.com/leanprover/elan')
    print(v.stdout.strip(), flush=True)
    if v.returncode or 'version 4.36.0' not in v.stdout:
        fail('Lean 4.36.0 is required')
    source = {p.stem: p.read_text(encoding='utf8') for p in sorted(BASE.glob('*.lean'))}
    needs = {m: [x for x in re.findall(r'^import (\w+)', s, re.M) if x in source]
             for m, s in source.items()}
    if len(source) != 12:
        fail(f'expected 12 modules, found {len(source)}')
    for m, s in source.items():
        if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', s, re.M):
            fail(m + '.lean contains sorry, native_decide or an axiom')
    axioms = {}
    with TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(2) as pool:
        env['LEAN_PATH'] = tmp

        def build(m):
            t = time.time()
            r = subprocess.run(['lean', '-o', str(Path(tmp) / (m + '.olean')), m + '.lean'],
                               cwd=BASE, env=env, capture_output=True, text=True, encoding='utf8')
            return m, r, time.time() - t
        done, running = set(), {}
        while len(done) < len(source):
            for m in source:
                if m not in done and m not in running and all(x in done for x in needs[m]):
                    running[m] = pool.submit(build, m)
            for f in cf.wait(running.values(), return_when=cf.FIRST_COMPLETED).done:
                m, r, t = f.result()
                del running[m]
                text = r.stdout + r.stderr
                if r.returncode or 'sorry' in text or re.search(r'\berror\b', text):
                    fail(m + '.lean\n' + text[-3000:])
                for name, used in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text):
                    axioms[name] = {x.strip() for x in used.split(',')}
                done.add(m)
                print(f'built {m} ({t:.0f} s)', flush=True)
    for name in EXPECTED:
        if name not in axioms:
            fail('no axiom report for ' + name)
        if not axioms[name] <= STANDARD:
            fail(f'{name} uses {sorted(axioms[name] - STANDARD)}')
        print(name, sorted(axioms[name]))
    print('PASS Lean: 12 modules, standard axioms only')


if __name__ == '__main__':
    main()
