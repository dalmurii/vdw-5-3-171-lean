"""Build a new, stand-alone Lean 4.36.0 proof tree for the native run.

Run this only in a new directory. No C source, object file, .olean or DLL
from an earlier run is copied. Uses just Python 3.11+ and Lean's tools.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MATH = Path('MathProof')


def lean_tool(name, bindir):
    path = shutil.which(name, path=str(bindir) if bindir else None)
    if not path:
        raise SystemExit(f'{name} not found. Set --lean-bin to the Lean bin directory.')
    return Path(path).resolve(strict=True)


def closure(name, order):
    if name in order:
        return
    source = ROOT / MATH / (name + '.lean')
    text = source.read_text('utf-8')
    for dep in re.findall(r'^(?:public )?import (?:all )?MathProof\.(\w+)\b', text, re.M):
        closure(dep, order)
    order.append(name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('dest', type=Path)
    p.add_argument('--lean-bin', type=Path)
    p.add_argument('--portable', action='store_true', help='omit -march=native')
    a = p.parse_args()
    lean = lean_tool('lean', a.lean_bin)
    leanc = lean_tool('leanc', a.lean_bin)
    env = dict(os.environ, LEAN_NUM_THREADS='2')
    env['PATH'] = str(lean.parent) + os.pathsep + env['PATH']
    ver = subprocess.check_output([lean, '--version'], text=True, env=env).strip()
    print(ver, flush=True)
    if not ver.startswith('Lean (version 4.36.0,'):
        raise SystemExit('Use the toolchain from lean-toolchain')
    target = a.dest.resolve()
    target.mkdir(parents=True, exist_ok=False)
    env['LEAN_PATH'] = str(target)
    (target / MATH).mkdir()
    names = []
    closure('W53Index', names)
    native = set(names)
    closure('W53Finite', names)
    if native != set((HERE / 'deps.txt').read_text('ascii').split()) | {'W53Engine', 'W53Index'}:
        raise SystemExit('Unexpected computational dependencies')
    for name in ('execute.py', 'join.py', 'deps.txt', 'End.lean.in', 'Omission.lean'):
        shutil.copyfile(HERE / name, target / name)
    shutil.copyfile(ROOT / 'lean-toolchain', target / 'lean-toolchain')
    for name in names:
        src = MATH / (name + '.lean')
        shutil.copyfile(ROOT / src, target / src)

    def run(*cmd):
        subprocess.run(cmd, cwd=target, env=env, check=True)

    for i, name in enumerate(names):
        print(f'{i+1}/{len(names)} {name}', flush=True)
        src = MATH / (name + '.lean')
        obj = src.with_suffix('.olean')
        c = src.with_suffix('.c')
        args = ['-c', c] if name in native else []
        # The first 14 dependencies and the imported proof module W53Machine
        # were compiled with the Lake package name "w53" in the recorded run.
        if name in native - {'W53Engine', 'W53Index'} or name == 'W53Machine':
            setup = src.with_suffix('.setup.json')
            info = dict(plugins=[], package='w53', options={}, name='MathProof.'+name,
                        isModule=True, importArts={}, dynlibs=[])
            (target/setup).write_text(json.dumps(info), encoding='utf-8')
            args = ['--setup', setup, *args]
        run(lean, '-DwarningAsError=true', '-o', obj, *args, src)
        if name in native:
            flags = ['-O2']
            if name in ('W53Engine', 'W53Index'):
                flags = ['-O3'] + ([] if a.portable else ['-march=native'])
            run(leanc, '-c', *flags, '-DNDEBUG', '-DLEAN_EXPORTING', c, '-o', name+'.o')
    suffix = '.dll' if os.name == 'nt' else '.dylib' if sys.platform == 'darwin' else '.so'
    objects = [name+'.o' for name in sorted(native - {'W53Engine','W53Index'})]
    objects.extend(['W53Index.o', 'W53Engine.o'])
    run(leanc, '-leanshared', '-shared', '-o', 'Compiled'+suffix, *objects)
    print('Prepared', target, 'with Compiled'+suffix, flush=True)


if __name__ == '__main__':
    main()
