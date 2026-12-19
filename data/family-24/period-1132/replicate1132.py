"""Optional, compute-intensive discovery replays in a fresh scratch directory."""
from pathlib import Path
import hashlib,subprocess,sys,os
import ledger1132 as ledger
import sample17,rapid,probe,finish17
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
def run(*args,**kw):subprocess.run(args,check=True,**kw)
def build(n,kind,output):
    if kind.endswith('.mm'):
        run('clang++','-O3','-std=c++17',f'-DREF={n}','-fobjc-arc','-framework','Metal','-framework','Foundation',src/kind,'-o','work/'+output)
    else:
        run('c++','-O3','-std=c++17',f'-DREF={n}','-DLANES=8',kind,'-o','work/'+output)
def seeds(p):return range(171,175 if p=='A' else 173)
def hits17(raw,site):
    out=[]
    for q in ledger.table(site/'sixth.csv'):
        p=q['source'][5:]
        prefix=q['rule'][:304+(p!='A')]
        ok=False
        for seed in seeds(p):
            name=p+str(seed)
            f=raw/(name+'.hits')
            lines=f.read_text().splitlines()
            assert all(r.startswith('hit ') and r.split()[1].startswith(prefix) for r in lines)
            assert (raw/(name+'.heads')).read_text()==(prefix+'\n')*192
            ok|=any(r.split()[1]==q['rule'] and r.split()[2]==q['time']for r in lines)
            out.append(dict(parent=p,seed=seed,trials=192*8192,limit=418000,hits=len(lines),sha256=ledger.digest(f)))
        assert ok
    return out
def tree(w,workers):
    build(17,src/'tree.cpp','tree17')
    build(17,src/'resolve.cpp','resolve')
    for p in 'ABC':
        d=26
        probe.search(p,d,workers)
        finish17.certify(w,w,p,d,True)
        for suffix in ('.csv','.txt','later.csv','success.csv','out.csv'):
            name=f't{p}d{d}'+suffix
            assert (w/name).read_bytes()==(src/name).read_bytes(),name
def metal(w):
    for n in [17,15]:
        build(n,'rapid.mm',f'g{n}')
        build(n,src/'paired.cpp',f'pair{n}')
    for p in 'ABC':
        for seed in seeds(p):sample17.screen(p,seed)
    ledger.write(w/'shared-runs.csv',hits17(w,src))
    assert (w/'shared-runs.csv').read_bytes()==(src/'shared-runs.csv').read_bytes()
    (w/'known').mkdir()
    (w/'known'/'hits').write_text(ledger.prior(src.parent/'period-972'))
    plans=[]
    for r in ledger.table(src/'runs.csv'):
        plans.append((r['run'],r['mode']))
        if r['run']=='known':continue
        rapid.sample(r['run'],int(r['limit']),int(r['seed']),int(r['repeat']),src/'inputs',int(r['blocks']))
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
    for n in (15,17):Path(f'targets{n}.txt').write_text(targets.table(n))
    for q in ledger.table(src/'sixth.csv'):
        p=q['source'][5:]
        (w/f'p{p}').write_text(q['rule'][:304+(p!='A')]+'\n')
    if mode=='tree':tree(w,int(workers))
    elif mode=='metal':metal(w)
    else:raise ValueError('Use tree or metal')
