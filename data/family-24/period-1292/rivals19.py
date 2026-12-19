"""Independent identification of period-1012 branches at reference nineteen."""
from pathlib import Path
from ledger1292 import table,write
import sys,subprocess
def build(d,exe):
    out=[];jobs=[]
    for row in table(d/'eighth.csv'):
        key=row['source'][5:]
        root=(d/f'p{key}n').read_text().strip()
        depth=24 if key in ('C','Cx1') else 21
        for i,q in enumerate(table(d/f'u{key}d{depth}out.csv')):
            assert q['period']=='1012'
            jobs.append(f"19 {root+q['added']} {q['full']} 1012\n")
            out.append(dict(branch=key,row=i+1))
    for row,line in zip(out,subprocess.check_output([exe],input=''.join(jobs),text=True).splitlines(),strict=True):
        keys='T x y heading a b c front'.split()
        vals=list(map(int,line.split()))
        assert len(vals)==16
        row.update(zip(keys,vals[8:]))
        row.update(zip(['next_'+s for s in keys],vals[:8]))
        assert row['next_front']==1 or row['front']==1
        assert [row[s]+row['next_'+s] for s in 'abc']==[17,15,13]
    return out
if __name__=='__main__':
    d=Path(sys.argv[1])
    rows=build(d,sys.argv[2])
    write(d/'competitors.csv',rows)
    print(len(rows),sum(x['front']==0 for x in rows))
