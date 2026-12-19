"""Reproduce the bounded trees or the optional Metal samples in fresh scratch."""
from pathlib import Path
import os,sys,subprocess
import ledger1212 as ledger
import sample18,rapid,probe,probe18,finish17,finish18,foldtree
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
PARENTS=['C','B1','C1','C2','C3','C4','C5','A']
def run(*args,**kw):subprocess.run(args,check=True,**kw)
def build(n,kind,output):
    if kind.endswith('.mm'):
        run('clang++','-O3','-std=c++17',f'-DREF={n}','-fobjc-arc','-framework','Metal','-framework','Foundation',src/kind,'-o','work/'+output)
    else:
        run('c++','-O3','-std=c++17',f'-DREF={n}','-DLANES=8',src/kind,'-o','work/'+output)
def shared(raw,site):
    out=[]
    data=ledger.table(site/'seventh.csv')
    for q in data:
        p=q['source'][5:]
        if p=='Cx1':continue
        seeds=[181,182] if p=='B1'else [181]
        if p.startswith('Min'):
            p=p.split('x')[0]
            cut=6+len(next(v['rule'] for v in ledger.table(site/'minimum.csv') if v['source'][5:]==p))
            seeds=sorted(int(x.stem[len(p):])for x in raw.glob(p+'18?.hits'))
            assert seeds
        else:
            assert p in PARENTS
            cut=345 if p=='A' else 337
        prefix=q['rule'][:cut]
        ok=False
        for seed in seeds:
            name=p+str(seed)
            f=raw/(name+'.hits')
            lines=f.read_text().splitlines()
            assert all(r.startswith('hit ') and r.split()[1].startswith(prefix)for r in lines)
            assert (raw/(name+'.heads')).read_text()==(prefix+'\n')*128
            ok|=any(r.split()[1]==q['rule'] and r.split()[2]==q['time']for r in lines)
            out.append(dict(parent=p,seed=seed,trials=128*8192,limit=490000,hits=len(lines),sha256=ledger.digest(f)))
        assert ok or (p=='C'and q['rule'][337:] in {z['added'] for z in ledger.table(site/'uCd21success.csv')})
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
    build(17,'tree.cpp','tree17')
    build(18,'tree.cpp','tree18')
    build(18,'resolve.cpp','resolve')
    for d in depths(src):
        probe.search('A',d,workers)
        finish17.certify(w,w,'A',d,True)
        same(w,f'tAd{d}')
    for p in PARENTS+[q['source'][5:]for q in ledger.table(src/'minimum.csv') if (src/f"u{q['source'][5:]}d21.csv").exists()]:
        probe18.search(p,21,workers)
        finish18.certify(w,w,p,21,True)
        same(w,f'u{p}d21')
def depths(folder):return sorted(int(f.stem[3:-3])for f in folder.glob('tAd*out.csv'))
def accelerated(w):
    """Recompute the reference-seventeen trees searched with Metal."""
    import controls
    build(17,'tree.cpp','tree17')
    build(17,'resolve.cpp','resolve')
    build(17,'front.mm','front')
    controls.check(src.parent/'period-1132',w/'front',w/'tree17')
    for ref in sorted(src.glob("F*.out")):
        d=int(ref.stem[1:])
        split=18 if d==26 else 20
        dest=w/ref.name
        with dest.open('x')as f:
            run(w/'front',str(d),str(split),'0',str(1<<(split-13)),'208',
                input=(w/'pA').read_text(),text=True,stdout=f)
        # Parallel deferrals may arrive in any order within a batch.
        assert list(foldtree.decode(dest,d,split))==list(foldtree.decode(ref,d,split))
        got=foldtree.recover(dest,w,d,split,w/'tree17','targets17.txt')
        if d==26:
            assert sorted(got)==sorted((src.parent/'period-1132/tAd26.txt').read_text().splitlines())
        else:
            finish17.certify(w,w,'A',d,True)
            same(w,f'tAd{d}')
def metal(w):
    for n in [18,16]:
        build(n,'rapid.mm',f'g{n}')
        build(n,'paired.cpp',f'pair{n}')
    for q in ledger.table(src/'shared-runs.csv'):sample18.screen(q['parent'],int(q['seed']))
    ledger.write(w/'shared-runs.csv',shared(w,src))
    assert (w/'shared-runs.csv').read_bytes()==(src/'shared-runs.csv').read_bytes()
    (w/'known').mkdir()
    (w/'known'/'hits').write_text(ledger.prior(src.parent/'period-1052'))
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
    for n in (16,17,18):Path(f'targets{n}.txt').write_text(targets.table(n))
    (w/'pA').write_text((src/'pA').read_text())
    for q in ledger.table(src/'seventh.csv'):
        p=q['source'][5:]
        if p in PARENTS:(w/f'p{p}n').write_text(q['rule'][:345 if p=='A' else 337]+'\n')
    for q in ledger.table(src/'minimum.csv'):
        p=q['source'][5:]
        (w/f'p{p}n').write_text(targets.target.prefix(18)+q['rule'][99:]+'\n')
    return w
if __name__=='__main__':
    assert __debug__
    mode,dst,workers=sys.argv[1:]
    w=setup(dst)
    if mode=='tree':tree(w,int(workers))
    elif mode=='accelerated':accelerated(w)
    elif mode=='metal':metal(w)
    else:raise ValueError('Use tree, accelerated or metal')
