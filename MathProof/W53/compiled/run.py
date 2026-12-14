"""Reproduce the compiler-dependent W53 proof with the pinned Lean toolchain."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

from review import HERE, ROOT, manifest


def bindir(where):
    if where:
        return where.resolve(strict=True)
    local = ROOT/'.tools/elan/toolchains/leanprover--lean4---v4.36.0/bin'
    if local.is_dir():
        return local
    return Path(subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True).strip())/'bin'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('work', type=Path, help='a new scratch directory, or a previous build with --resume')
    p.add_argument('--lean-bin',type=Path)
    p.add_argument('--workers',type=int,default=4,choices=range(1,17))
    p.add_argument('--resume',action='store_true')
    p.add_argument('--sample',action='store_true',help='run job 77 and a negative control only')
    p.add_argument('--portable',action='store_true',help='avoid -march=native at initial build')
    a = p.parse_args()
    work = a.work.resolve()
    directory = bindir(a.lean_bin)
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=str(work))
    env['PATH'] = str(directory)+os.pathsep+env['PATH']
    lean = shutil.which('lean',path=str(directory))
    if not lean:
        p.error(f'lean not found in {directory}')

    def run(*cmd, cwd=work):
        subprocess.run(cmd, check=True, cwd=cwd, env=env)

    python = [sys.executable,'-B','-X','utf8']
    if not a.resume:
        opts = ['--portable'] if a.portable else []
        run(*python,HERE/'prepare.py',work,'--lean-bin',directory,*opts,cwd=ROOT)
    else:
        if not work.is_dir():
            p.error('No work directory to resume')
        for key in manifest():
            if key.endswith('.lean') and '/compiled/' not in key:
                if (ROOT/key).read_text('utf8') != (work/key).read_text('utf8'):
                    p.error(f'Fresh directory required after source change: {key}')
        for key in ('execute.py','join.py','deps.txt','Omission.lean','End.lean.in'):
            if (HERE/key).read_text('utf8') != (work/key).read_text('utf8'):
                p.error(f'Fresh directory required after script change: {key}')
    ext = '.dll' if os.name == 'nt' else '.dylib' if sys.platform == 'darwin' else '.so'
    lib = work/('Compiled'+ext)
    subset = ['--first','77','--stop','78'] if a.sample else []
    run(*python,work/'execute.py','--root',ROOT,'--lib',lib,'--workers',str(a.workers),*subset)
    if a.sample:
        run(lean,'--load-dynlib='+str(lib),'-DwarningAsError=true','-o','Omission.olean','Omission.lean')
        print('Sample passed. Job 77 accepted the full list and rejected the one-element omission.')
        print('This sample is insufficient for the final conclusion.')
        return
    if (work/'pause-after-jobs').exists():
        print('Paused after active jobs. Use --resume after removing the pause marker.')
        return
    run(*python,work/'join.py','--root',ROOT)
    run(*python,HERE/'review.py','--work',work)


if __name__ == '__main__':
    main()
