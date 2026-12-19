"""Resolve every depth-28 branch. Counts always use unwrapped departure ranks."""
import csv,subprocess,sys,itertools
from pathlib import Path

def run(cmd,words):
 return subprocess.check_output(cmd,input=''.join(w+'\n'for w in words),text=True).splitlines()
def resolve(folder,dest):
 root=Path('work')
 base=(root/'p15').read_text().strip()
 assert len(base)==239
 def test(words):
    series=run([root/'resolve','600000'],words)
    assert len(series)==len(words)
    for i,z in enumerate(series):
        t,w,*rest=z.split()
        assert w==words[i]
        if t=='open':
            # Revisit the same prefix and any missing descendants with the longer deadline.
            block=run([root/'tree15','targets15.txt','1150000',str(267-len(w))],[w])
            peaks=[f.split()[1] for f in block[:-1] if f.startswith('pending ')]
            extra=run([root/'resolve','1150000'],peaks)
            assert all(f.startswith('locked ')for f in extra)
            series[i]='again '+block[-1]+'\n'+'\n'.join(extra+[f for f in block[:-1] if f.startswith('hit ')])
        else: assert t=='locked'
    return series
 def rows(file):return list(csv.DictReader(open(folder/file)))
 counts=rows('depth28.csv')
 assert [q['added']for q in counts]==[''.join(u)for u in itertools.product('LR',repeat=8)]
 found=[];locked=[];again=[]
 lines=(folder/'hits28.txt').read_text().splitlines()
 pending=[q.split()[1]for q in lines if q.startswith('pending ')]
 assert len(pending)==len(set(pending))==sum(int(q['deadline'])for q in counts)
 found.extend(q for q in lines if q.startswith('hit '))
 assert len(found)==sum(int(q['hits'])for q in counts)
 def family(q,terms,depth):
    assert int(q['nodes'])==2*(int(q['exhausted'])+len(terms))-1
    assert int(q['exhausted'])+sum(1<<(267-len(w)) for w in terms)==1<<depth
    assert len(set(terms))==len(terms)
    seq=sorted(terms)
    assert all(not b.startswith(a) for a,b in zip(seq,seq[1:]))
 for q in counts:
    terms=[u.split()[1] for u in lines if u.split()[1].startswith(base+q['added'])]
    family(q,terms,20)
 for data in test(pending):
    tail=data.splitlines()
    if data.startswith('again '):
        _,_,w,n,a,b,c,t,m=tail.pop(0).split()
        again.append(dict(added=w[239:],nodes=n,exhausted=a,deadline=b,hits=c,last=t,steps=m))
        assert len(tail)==int(b)+int(c)
        family(again[-1],[u.split()[1] for u in tail],267-len(w))
    for line in tail:
        if line.startswith('hit '):found.append(line);continue
        z,w,p,dx,dy,path,pose,full=line.split()
        assert z=='locked' and w.startswith(base) and p!='1132'
        locked.append(dict(added=w[239:],period=p,dx=dx,dy=dy,path=path,pose=pose,full=full))
 def save(name,data):
    with (dest/name).open('w')as f:
        c=csv.DictWriter(f,list(data[0]),lineterminator='\n')
        c.writeheader();c.writerows(data)
 save('locked.csv',locked);save('longer.csv',again)
 (dest/'wins.txt').write_text(''.join(l+'\n' for l in found))
 print(len(again),'reopened',len(locked),'locked',sum(1<<(28-len(r['added']))for r in locked),'blocked',len(found),'target')
if __name__=='__main__':resolve(*map(Path,sys.argv[1:]))
