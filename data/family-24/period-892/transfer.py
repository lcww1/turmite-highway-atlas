"""Carry the exact sequence of post-prefix choices to another reference.
Stop on a raw entrance, on the next unspecified read or at the deadline."""
from pathlib import Path
import sys,subprocess,tempfile,csv
from collections import Counter
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'period-732'),str(here.parent/'realisation')]
import targets,target
def experiment(rows):
    out=[]
    with tempfile.TemporaryDirectory()as d:
        folder=Path(d)
        for n in (11,12,13,14):
            code=folder/'scan'
            subprocess.run(['c++','-std=c++17','-O3',f'-DREF={n}',here/'transfer.cpp','-o',code],check=True)
            data=folder/'counts'
            data.write_text(targets.table(n))
            lines=[target.prefix(n)+target.cycle(r['rule'],int(r['peak']))[69:]for r in rows]
            result=subprocess.check_output([code,data,'200000'],input='\n'.join(lines)+'\n',text=True)
            for r,w,s in zip(rows,lines,result.splitlines(),strict=True):
                kind,t,j,x,y,h=s.split()
                if n==12:
                    assert kind=='entry' and t==r['time'] and (x,y,h)==tuple(r[k]for k in ('x','y','heading'))
                    assert int(j)==99*int(r['a'])+11*int(r['b'])+int(r['c'])
                if kind=='entry':assert 0<=int(j)<(n-4)*(n-3)*(n-1)
                out.append(dict(order=r['order'],n=n,free=len(w)-(6*n-3),result=kind,time=t,phase=j,x=x,y=y,heading=h))
            print(n,Counter(z['result']for z in out if z['n']==n),flush=True)
    return out
if __name__=='__main__':
    from ledger import table,write
    folder=Path(sys.argv[1])
    write(folder/'transfer.csv',experiment(table(folder/'fixed12.csv')))
