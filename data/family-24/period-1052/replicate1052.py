"""Optional, compute-intensive discovery replays in a fresh scratch directory."""
from pathlib import Path
import hashlib,subprocess,sys,os
import ledger1052 as ledger
import sample14,rapid,probe,finish16
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
def run(*args,**kw):subprocess.run(args,check=True,**kw)
def build(n,kind,output):
    if kind.endswith('.mm'):
        run('clang++','-O3','-std=c++17',f'-DREF={n}','-fobjc-arc','-framework','Metal','-framework','Foundation',src/kind,'-o','work/'+output)
    else:
        run('c++','-O3','-std=c++17',f'-DREF={n}','-DLANES=8',kind,'-o','work/'+output)
def hits16(raw,site):
    out=[]
    for q in ledger.table(site/'fifth.csv'):
        size=q['parent']
        prefix=q['rule'][:93+int(size)]
        ok=False
        for seed in range(1,5):
            f=raw/f'g{size}-{seed}.hit'
            lines=sorted(f.read_text().splitlines())
            assert all(r.startswith('hit ') and r.split()[1].startswith(prefix)for r in lines)
            ok|=any(r.split()[1]==q['rule'] and r.split()[2]==q['time']for r in lines)
            out.append(dict(parent=size,seed=seed,trials=1048576,limit=356000,hits=len(lines),sha256=hashlib.sha256(''.join(r+'\n'for r in lines).encode()).hexdigest()))
        assert ok
    return out
def tree(w,workers):
    build(16,src/'tree.cpp','tree16')
    build(16,src/'resolve.cpp','resolve')
    for p,d in [(180,26),(181,27)]:
        probe.search(p,d,workers)
        finish16.certify(w,w,p,d,True)
        for suffix in ('.csv','.txt','later.csv','success.csv','out.csv'):
            name=f't{p}d{d}'+suffix
            assert (w/name).read_bytes()==(src/name).read_bytes(),name
def metal(w):
    for n in [16,14]:
        build(n,'screen.mm',f'g{n}')
        build(n,base/'paired.cpp',f'pair{n}')
    build(14,'rapid.mm','fast')
    (w/'empty.mask').touch()
    for p in [180,181]:
        for seed in range(1,5):
            data=subprocess.check_output([w/'g16','356000',str(seed),'1048576',w/f'p{p}',w/'empty.mask','14'],text=True)
            with (w/f'g{p}-{seed}.hit').open('w') as f:
                run(w/'pair16','targets16.txt','356000',input=''.join(q+'\n'for q in sorted(set(data.splitlines()))),text=True,stdout=f)
    ledger.write(w/'shared-runs.csv',hits16(w,src))
    assert (w/'shared-runs.csv').read_bytes()==(src/'shared-runs.csv').read_bytes()
    (w/'known').mkdir()
    (w/'known'/'hits').write_text(ledger.prior(src.parent/'period-892'))
    plans=[]
    for r in ledger.table(src/'runs.csv'):
        plans.append((r['run'],r['mode']))
        if r['run']=='known':continue
        engine=rapid if r['mode']=='cached' else sample14
        engine.sample(r['run'],int(r['limit']),int(r['seed']),int(r['repeat']),src/'inputs',int(r['blocks']))
    ledger.write(w/'runs.csv',ledger.build(w,src,plans))
    assert (w/'runs.csv').read_bytes()==(src/'runs.csv').read_bytes()
if __name__=='__main__':
    assert __debug__
    mode,dst,workers=sys.argv[1:]
    sys.path.insert(0,str(base))
    import targets
    d=Path(dst).resolve()
    d.mkdir()
    os.chdir(d)
    w=Path('work');w.mkdir()
    for n in (14,16):Path(f'targets{n}.txt').write_text(targets.table(n))
    for q in ledger.table(src/'fifth.csv'):
        p=int(q['parent'])
        (w/f'p{p}').write_text(q['rule'][:93+p]+'\n')
    if mode=='tree':tree(w,int(workers))
    elif mode=='metal':metal(w)
    else:raise ValueError('Use tree or metal')
