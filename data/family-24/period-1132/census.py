"""Reconstruct both 21-turn entrances for each compatible terminal prefix."""
from pathlib import Path
from collections import Counter
from ledger1132 import table,write
import subprocess,sys
def census(d,prog,parts='ABC'):
    jobs=[];out=[]
    for name,src,f,i,k,n in [('15','period-972','fourth',0,239,15),('180','period-1052','fifth',0,273,16),('181','period-1052','fifth',1,274,16)]+[(p,d.name,'sixth',j,304+(p!='A'),17) for j,p in enumerate('ABC') if p in parts]:
        folder=d.parent/src
        start=table(folder/(f+'.csv'))[i]['rule'][:k]
        file='locked'if n==15 else 't'+name+'d'+str(27 if name=='181'else 26)+'out'
        for j,r in enumerate(table(folder/(file+'.csv'))):
            if int(r['period'])!=56*n-52:continue
            jobs.append(f"{n} {start+r['added']} {r['full']} {r['period']}\n")
            out.append(dict(tree=name,row=j+1,period=r['period']))
    data=subprocess.check_output([prog],input=''.join(jobs),text=True).splitlines()
    for q,line in zip(out,data,strict=True):
        keys='T x y heading a b c front'.split()
        vals=list(map(int,line.split()))
        assert len(vals)==16
        q.update(zip(keys,vals[8:]))
        q.update(zip(['next_'+s for s in keys],vals[:8]))
        n=(int(q['period'])+52)//56
        assert [q[h]+q['next_'+h]for h in 'abc']==[n-2,n-4,n-6]
        assert q['front'] or q['next_front']
    for name in sorted(set(q['tree']for q in out)):
        rows=[q for q in out if q['tree']==name]
        print(name,len(rows),Counter((q['front'],q['next_front'])for q in rows),len(set(tuple(q[h]for h in 'abc')for q in rows)),Counter(tuple(q[h]for h in 'abc')for q in rows).most_common(3))
    return out
if __name__=='__main__':
    d=Path(sys.argv[1])
    write(Path(sys.argv[3]),census(d,sys.argv[2],*sys.argv[4:]))
