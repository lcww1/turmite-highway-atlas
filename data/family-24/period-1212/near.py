"""Audit an apparent repeat and its first contradiction before the next choice."""
from collections import defaultdict
def explain(word,period,first,clock):
    p=period
    x=y=h=0
    tape=defaultdict(int);data=[]
    failed=None
    for t in range(clock+200000):
        z=tape[x,y]
        data.append((x,y,h,z))
        if t==first+p:
            dx=x-data[first][0];dy=y-data[first][1]
        if t>=first+p and not failed:
            X,Y,H,Z=data[t-p]
            if (x,y,h,z)!=(X+dx,Y+dy,H,Z):
                failed=dict(break_at=t,x=x,y=y,heading=h,expected=Z,actual=z)
                assert t>clock
        if z==len(word):
            assert failed and t>clock
            return dict(added=word[304:],apparent=p,full=first,dx=dx,dy=dy,clock=clock,**failed,next_read=t)
        tape[x,y]+=1
        h=(h+(1 if word[z]=='R' else -1))%4
        x+=(0,1,0,-1)[h];y+=(1,0,-1,0)[h]
    raise ValueError('Keep observing')
if __name__=='__main__':
    import sys
    from pathlib import Path
    from ledger1212 import write
    records=[]
    for line in open(sys.argv[1]):
        if line.startswith('unprotected '):
            _,w,*ns=line.split()
            records.append(explain(w,*map(int,ns)))
    write(Path(sys.argv[2]),records)
