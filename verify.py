#!/usr/bin/env python3
"""Rebuild the archived proof in an existing Mathlib v4.36.0 checkout.
Requires Python 3, Lake/Lean 4.36.0 and the Mathlib dependency/cache setup.
The script never overwrites a differing .lean file. Existing .olean outputs
for the six custom modules are regenerated. Logs are written locally.
"""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ['MizziPrimeQuotient', 'MizziPrimeLift', 'MizziFinal2Fixed',
           'MizziFirstReduction', 'MizziFirstTwoPower', 'MizziFirstFinal']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
AUDIT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mathlib', type=Path, help='Mathlib v4.36.0 checkout with cache')
    ap.add_argument('--hash-only', action='store_true', help='verify source bytes without Lean')
    ap.add_argument('--evidence-only', action='store_true', help='check archived audit excerpts without Lean')
    args = ap.parse_args()
    if args.hash_only and args.evidence_only:
        ap.error('choose only one of --hash-only and --evidence-only')
    hashes = dict((p, h) for h, p in (l.split(None, 1) for l in (ROOT/'SHA256SUMS').read_text().splitlines()))
    for name in MODULES:
        rel = f'lean/{name}.lean'
        if digest(ROOT/rel) != hashes[rel]:
            raise SystemExit(f'Hash mismatch: {rel}')
    print('Six source hashes match.', flush=True)
    if args.evidence_only:
        actual = {}
        for file in sorted((ROOT/'evidence').glob('*-audit.txt')):
            for match in AUDIT.finditer(file.read_text(encoding='utf-8')):
                decl, axioms = match.groups()
                if decl in actual:
                    raise SystemExit(f'Duplicate audit: {decl}')
                deps = set(a.strip() for a in (axioms or '').split(',') if a.strip())
                if not deps <= ALLOWED:
                    raise SystemExit(f'Unexpected axioms: {decl}: {deps-ALLOWED}')
                actual[decl] = deps
        expected_all = set()
        for name in MODULES:
            expected = {'MizziCore.' + d for d in re.findall(r'^#print axioms\s+(\w+)', (ROOT/'lean'/f'{name}.lean').read_text(encoding='utf-8'), re.M)}
            if expected & expected_all:
                raise SystemExit('Duplicate expected declarations')
            expected_all |= expected
            count = len(expected & actual.keys())
            print(f'{name}: {count}/{len(expected)} archived audits')
        if set(actual) != expected_all or len(expected_all) != 82:
            raise SystemExit(f'Evidence mismatch: missing {expected_all-set(actual)}, extra {set(actual)-expected_all}')
        print('82/82 archived audit excerpts match; no new Lean compilation performed.')
        return
    if args.hash_only:
        return
    if args.mathlib is None:
        ap.error('--mathlib is required unless --hash-only is used')
    target = args.mathlib.resolve()
    if not (target/'Mathlib').is_dir() or not (target/'lakefile.lean').is_file():
        raise SystemExit('Not a Mathlib checkout')
    toolchain = (target/'lean-toolchain').read_text().strip()
    if toolchain != 'leanprover/lean4:v4.36.0':
        raise SystemExit(f'Unexpected Mathlib toolchain: {toolchain}')
    ver = subprocess.run(['lake','env','lean','--version'], cwd=target, capture_output=True, text=True, encoding='utf-8', errors='replace', check=True).stdout
    print(ver.strip(), flush=True)
    if not re.search(r'\bversion 4\.36\.0,', ver):
        raise SystemExit('Expected Lean 4.36.0 release')
    # Validate all destination source files before copying any.
    for name in MODULES:
        src, dst = ROOT/'lean'/f'{name}.lean', target/f'{name}.lean'
        if dst.exists() and digest(dst) != digest(src):
            raise SystemExit(f'Refusing to overwrite differing source: {dst}. Use a clean checkout.')
    for name in MODULES:
        src, dst = ROOT/'lean'/f'{name}.lean', target/f'{name}.lean'
        if not dst.exists():
            shutil.copyfile(src, dst)
    out = target/'.lake/build/lib/lean'
    out.mkdir(parents=True, exist_ok=True)
    logs = ROOT/'verification-logs'
    logs.mkdir(exist_ok=True)
    total = 0
    for name in MODULES:
        print(f'Checking {name} ...', flush=True)
        proc = subprocess.run(['lake','env','lean','-o',f'.lake/build/lib/lean/{name}.olean',f'{name}.lean'], cwd=target, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
        (logs/f'{name}.txt').write_text(proc.stdout, encoding='utf-8')
        if proc.returncode != 0 or re.search(r': error(?:\b|\()',proc.stdout):
            print(proc.stdout)
            raise SystemExit(f'Compilation failed: {name}')
        expected = set(re.findall(r'^#print axioms\s+(\w+)', (ROOT/'lean'/f'{name}.lean').read_text(encoding='utf-8'), re.M))
        actual = {}
        for match in AUDIT.finditer(proc.stdout):
            decl, axioms = match.groups()
            actual[decl.rsplit('.',1)[-1]] = set(a.strip() for a in (axioms or '').split(',') if a.strip())
        if set(actual) != expected:
            raise SystemExit(f'Audit mismatch for {name}: missing {expected-set(actual)}, extra {set(actual)-expected}')
        for decl, deps in actual.items():
            if not deps <= ALLOWED:
                raise SystemExit(f'Unexpected axioms: {decl}: {deps-ALLOWED}')
        total += len(actual)
        print(f'{len(actual)}/{len(expected)} audit checks passed.', flush=True)
    if total != 82:
        raise SystemExit(f'Unexpected total {total}')
    print('82/82 audits passed; all six modules compiled.')

if __name__ == '__main__':
    main()
