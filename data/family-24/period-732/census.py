"""Retain one row per distinct (reference, literal word, entrance) across published screens."""
import csv,subprocess,sys
from pathlib import Path
from collections import Counter
BASE=Path(__file__).resolve().parent
def positives(root):
    pos={}
    for p in [492,572,652,732]:
        for name in ['proposals','other_phases']:
            f=root/f'period-{p}'/(name+'.csv')
            if not f.is_file():continue
            for r in csv.DictReader(f.open()):
                w=r['rule']
                n=w.index('R')+2
                entry=tuple([n,w]+[int(r[k]) for k in ('time','index','x','y','heading')])
                pos.setdefault(entry,(p,r['scan']))
    return pos
def run(old,exe):
    data=''.join(' '.join(map(str,v))+'\n' for v in old)
    p=subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
    rows=[]
    for v,line in zip(old,p.stdout.splitlines(),strict=True):
        n,w,t,j,x,y,h=v
        a,c=divmod(j,n-1);a,b=divmod(a,n-3)
        q=dict(n=n,rule=w,time=t,index=j,x=x,y=y,heading=h,a=a,b=b,c=c,order=min(j,(n-4)*(n-3)*(n-1)-1-j),source_period=old[v][0],scan=old[v][1])
        q.update(zip([z+k for z in 'FG'for k in ('','pre','east','south','sr','nr')],map(int,line.split()),strict=True))
        rows.append(q)
    return rows
def unusual(q):
    m=q['n']-2
    return any([q[z+k]for k in ('','pre','east','south','sr','nr')]!=[m+1,2*m+1,m,m+1,1,0]for z in 'FG')
if __name__=='__main__':
 old=positives(Path(sys.argv[1]))
 rows=run(old,sys.argv[2])
 print(len(rows),Counter((q['n'],q['F'],q['G'])for q in rows))
 odd=[q for q in rows if unusual(q)]
 for q in odd:print(q['n'],q['time'],q['order'],q['F'],q['G'],q['Fpre'],q['Feast'],q['Gpre'],q['Geast'])
 with Path('anomalies.csv').open('w')as f:
    c=csv.DictWriter(f,odd[0],lineterminator='\n');c.writeheader();c.writerows(odd)
