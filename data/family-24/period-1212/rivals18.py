"""Independent identification of period-956 branches at reference eighteen."""
from pathlib import Path
from ledger1212 import table,write
import sys,subprocess
def build(d,exe):
    out=[];jobs=[]
    for row in table(d/'seventh.csv'):
        key=row['source'][5:]
        if key.startswith('Min'):
            key=key.split('x')[0]
            if not (d/f'u{key}d21out.csv').exists():continue
            size=6+len(next(q['rule']for q in table(d/'minimum.csv')if q['source']=='seven'+key))
        else:
            if key not in ('B1','C','C1','C2','C3','C4','C5','A'):continue
            size=345 if key=='A'else 337
        root=row['rule'][:size]
        for i,q in enumerate(table(d/f'u{key}d21out.csv')):
            assert q['period']=='956'
            jobs.append(f"18 {root+q['added']} {q['full']} 956\n")
            out.append(dict(branch=key,row=i+1))
    for row,line in zip(out,subprocess.check_output([exe],input=''.join(jobs),text=True).splitlines(),strict=True):
        keys='T x y heading a b c front'.split()
        vals=list(map(int,line.split()))
        assert len(vals)==16
        row.update(zip(keys,vals[8:]))
        row.update(zip(['next_'+s for s in keys],vals[:8]))
        assert row['next_front']==1 or row['front']==1
        assert [row[s]+row['next_'+s] for s in 'abc']==[16,14,12]
        assert (row['a'],row['b'],row['c'])!=(8,7,6)
    return out
if __name__=='__main__':
    d=Path(sys.argv[1])
    rows=build(d,sys.argv[2])
    write(d/'competitors.csv',rows)
    print(len(rows),sum(x['front']==0 for x in rows))

def classify_a(d,exe):
    """Read both aligned blocks of every period-900 lock in the deepest A tree."""
    src=max(d.glob('tAd*out.csv'),key=lambda p:int(p.stem[3:-3]))
    root=(d/'pA').read_text().strip()
    data=table(src)
    assert all(q['period']=='900' for q in data)
    jobs=''.join(f"17 {root+q['added']} {q['full']} 900\n" for q in data)
    out=[]
    keys='T x y heading a b c front'.split()
    for q,line in zip(data,subprocess.check_output([exe],input=jobs,text=True).splitlines(),strict=True):
        row=dict(added=q['added'])
        vals=list(map(int,line.split()))
        assert len(vals)==16
        row.update(zip(keys,vals[8:]))
        row.update(zip(['next_'+s for s in keys],vals[:8]))
        assert row['next_front']==1 or row['front']==1
        assert [row[s]+row['next_'+s] for s in 'abc']==[15,13,11]
        out.append(row)
    return out
