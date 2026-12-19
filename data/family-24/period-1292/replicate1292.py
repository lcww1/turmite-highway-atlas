"""Reproduce the bounded trees or the optional Metal samples in fresh scratch."""
from pathlib import Path
import os,sys,subprocess
import ledger1292 as ledger
import sample19,rapid,probe19,finish19
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
def run(*args,**kw):subprocess.run(args,check=True,**kw)
def build(n,kind,output):
    if kind.endswith('.mm'):
        run('clang++','-O3','-std=c++17',f'-DREF={n}','-fobjc-arc','-framework','Metal','-framework','Foundation',src/kind,'-o','work/'+output)
    else:
        run('c++','-O3','-std=c++17',f'-DREF={n}','-DLANES=8',src/kind,'-o','work/'+output)
def shared(raw,d):
    out=[]
    for q in ledger.table(d/'eighth.csv'):
        key=q['source'][5:]
        prefix=(d/f'p{key}n').read_text().strip()
        assert q['rule'].startswith(prefix)
        selected=False
        for f in sorted(raw.glob(key+'19?.hits')):
            seed=int(f.stem[-3:])
            lines=f.read_text().splitlines()
            assert all(r.startswith('hit ') and r.split()[1].startswith(prefix)for r in lines)
            assert f.with_suffix('.heads').read_text()==(prefix+'\n')*128
            selected|=any(r.split()[1]==q['rule'] and r.split()[2]==q['time'] for r in lines)
            out.append(dict(parent=key,seed=seed,trials=128*8192,limit=580000 if seed==191 else 640000,blocks=14 if seed==191 else 18,hits=len(lines),sha256=ledger.digest(f)))
        assert selected,key
    return out
def same(w,name):
    # Lane partitioning and deferred border cases can change work counts.
    def load(path):
        return [{k:v for k,v in r.items()if k!='steps'} for r in ledger.table(path)]
    assert load(w/(name+'.csv'))==load(src/(name+'.csv'))
    assert sorted((w/(name+'.txt')).read_text().splitlines())==sorted((src/(name+'.txt')).read_text().splitlines())
    for suffix in ('later.csv','success.csv','out.csv'):
        assert sorted((w/(name+suffix)).read_text().splitlines())==sorted((src/(name+suffix)).read_text().splitlines())
def tree(w,workers):
    build(19,'tree.cpp','tree19')
    build(19,'resolve.cpp','resolve')
    for q in ledger.table(src/'eighth.csv'):
        p=q['source'][5:]
        for depth in ([21,24] if p in ('C','Cx1') else [21]):
            probe19.search(p,depth,workers)
            finish19.certify(w,w,p,depth,True)
            same(w,f'u{p}d{depth}')
def metal(w):
    for n in [19,17]:
        build(n,'rapid.mm',f'g{n}')
        build(n,'paired.cpp',f'pair{n}')
    for q in ledger.table(src/'shared-runs.csv'):sample19.screen(q['parent'],int(q['seed']))
    ledger.write(w/'shared-runs.csv',shared(w,src))
    assert (w/'shared-runs.csv').read_bytes()==(src/'shared-runs.csv').read_bytes()
    (w/'known').mkdir()
    (w/'known'/'hits').write_text(ledger.prior(src.parent/'period-1212'))
    (w/'known/done').touch()
    plans=[]
    for r in ledger.table(src/'runs.csv'):
        plans.append((r['run'],r['mode']))
        if r['run']=='known':continue
        rapid.sample(r['run'],int(r['limit']),int(r['seed']),int(r['repeat']),src/'inputs',int(r['blocks']))
    ledger.write(w/'runs.csv',ledger.build(w,src,plans))
    assert (w/'runs.csv').read_bytes()==(src/'runs.csv').read_bytes()
def setup(dst):
    sys.path.insert(0,str(base))
    import targets
    d=Path(dst).resolve();d.mkdir()
    os.chdir(d)
    w=Path('work');w.mkdir()
    for n in [17,19]:
        Path(f'targets{n}.txt').write_text(targets.table(n))
    for f in src.glob('p*n'):
        (w/f.name).write_bytes(f.read_bytes())
    return w
if __name__=='__main__':
    assert __debug__
    mode,dst,workers=sys.argv[1:]
    w=setup(dst)
    if mode=='tree':tree(w,int(workers))
    elif mode=='metal':metal(w)
    else:raise ValueError('Use tree or metal')
