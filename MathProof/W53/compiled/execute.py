"""Run one explicit compiler-dependent Lean proof per worker.
This is a separate experiment. It does not relax the kernel-only verifier.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from time import monotonic

def stamp():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def source(j):
    return f"""import MathProof.W53Index

/- This result trusts Lean's compiled computation for the stated expression. -/
namespace MathProof.W53.Compiled
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem part{j:03} : Engine.batch {j} = true := by decide +native
#print axioms part{j:03}

end MathProof.W53.Compiled
"""

def save(path, obj):
    temp = path.with_suffix('.partial')
    temp.write_text(json.dumps(obj, indent=2, sort_keys=True)+'\n', encoding='utf-8', newline='\n')
    temp.replace(path)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lib', type=Path, required=True)
    p.add_argument('--root', type=Path, required=True)
    p.add_argument('--workers', type=int, default=6)
    p.add_argument('--first', type=int, default=0)
    p.add_argument('--stop', type=int, default=512)
    p.add_argument('--max-seconds',type=int,default=10800)
    a=p.parse_args()
    if not (0 <= a.first < a.stop <= 512 and 1<=a.workers<=16):
        p.error("Invalid bounds")
    lean = Path(shutil.which("lean")).resolve(strict=True)
    lib=a.lib.resolve(strict=True)
    root=a.root.resolve(strict=True)
    modules=(Path('deps.txt').read_text(encoding='ascii').split()+['W53Engine','W53Index'])
    src=[Path('MathProof')/(name+'.lean') for name in modules]
    srcs={path.as_posix():digest(root/path) for path in src}
    for path in src:
        if path.exists() and (root/path).read_text('utf8')!=path.read_text('utf8'):
            raise ValueError(f'mismatched source {path}')
    bins={file.as_posix():digest(file) for name in modules
          for file in sorted(Path('MathProof').glob(name+'.*'))
          if file.suffix in ('.olean','.private','.server','.ir')}
    if not all(path.with_suffix('.olean').as_posix() in bins for path in src):
        raise ValueError('missing module')
    inputs={'lean':subprocess.check_output([lean,'--version'],text=True).strip(),
            'executable':digest(lean),'library':digest(lib),'sources':srcs,'modules':bins,
            'source_generator':sha256(''.join(source(i) for i in range(512)).encode()).hexdigest()}
    workers=Path('W53Runs')
    workers.mkdir(exist_ok=True)
    runs=Path('jobdata')
    runs.mkdir(exist_ok=True)
    state=runs/'inputs.json'
    if not state.exists():
        if list(runs.glob('answer*.json')):
            raise ValueError('refusing to attach new metadata to existing outputs')
        save(state,inputs)
    if json.loads(state.read_text())!=inputs:
        raise ValueError("input changed since start, use a new folder")
    pin=digest(state)
    env=dict(os.environ, LEAN_PATH=str(Path.cwd()),LEAN_NUM_THREADS="1")
    flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0
    def one(j):
        name=f'B{j:03}'
        lean_file=workers/(name+'.lean')
        obj=lean_file.with_suffix('.olean')
        receipt=runs/f'answer{j:03}.json'
        text=source(j)
        if receipt.exists():
            prev=json.loads(receipt.read_text())
            if not (prev['job']==j and prev['pin']==pin and lean_file.read_text('utf8')==text
                    and prev['source']==digest(lean_file) and prev['output']==digest(obj)
                    and prev['returncode']==0):
                raise ValueError(f'stale worker {j}')
            return 0
        lean_file.write_text(text,encoding='utf-8',newline='\n')
        parms=[str(lean),'--load-dynlib='+str(lib),'-DwarningAsError=true','-o',str(obj),str(lean_file)]
        wall=monotonic()
        start=stamp()
        res=subprocess.run(parms,env=env,creationflags=flags,timeout=a.max_seconds,
                           capture_output=True,text=True,encoding='utf8')
        elapsed=round(monotonic()-wall,3)
        ans=dict(job=j,start=start,finished=stamp(),seconds=elapsed,pin=pin,
                 returncode=res.returncode,source=digest(lean_file),stdout=res.stdout.strip(),
                 stderr=res.stderr.strip())
        target=f'MathProof.W53.Compiled.part{j:03}'
        if (res.returncode or not obj.exists() or
                not res.stdout.startswith("'"+target+"' depends on axioms:") or
                '_native.' not in res.stdout or 'sorryAx' in res.stdout):
            save(runs/f'failure{j:03}.json',ans)
            raise RuntimeError(f"worker {j} did not verify: {res.stdout[:450]} {res.stderr[:250]}")
        ans['output']=digest(obj)
        save(receipt,ans)
        return elapsed
    def indices():
        i=a.first
        while i<a.stop:
            policy=Path('worker-count.txt')
            if policy.exists():
                value=int(policy.read_text('ascii').strip())
                if not 1<=value<=16: raise ValueError('invalid width')
                count=min(a.workers,value)
            else: count=a.workers
            if Path('pause-after-jobs').exists(): break
            yield i,count
            i+=1
    print(stamp(),'start',a.first,a.stop,'workers',a.workers,'pin',pin,flush=True)
    total=0
    t0=monotonic()
    with ThreadPoolExecutor(a.workers) as pool:
        active={}
        jobs=iter(indices())
        nxt=next(jobs,None)
        while nxt or active:
            while nxt and len(active)<nxt[1]:
                j=nxt[0]
                active[pool.submit(one,j)]=j
                nxt=next(jobs,None)
            if not active: break
            fut=next(as_completed(active))
            j=active.pop(fut)
            sec=fut.result()
            total+=1
            if sec>0:
                print(stamp(),j,sec,'total',total,round(monotonic()-t0,1),flush=True)
    if any(digest(root/path)!=want for path,want in inputs['sources'].items()) or digest(lib)!=inputs['library']:
        raise RuntimeError('input changed during run')
    print(stamp(),'ended',total,'verified',len(list(runs.glob('answer*.json'))),flush=True)

if __name__=='__main__':
    main()
