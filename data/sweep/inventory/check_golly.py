"""Optional cross-check with an installed, unmodified 5.0 Turmite Golly bridge."""
import time
import shutil,sys,csv,hashlib
from pathlib import Path
from family import *
from example import sample
assert __debug__
src,dest,out=map(Path,sys.argv[1:])
dest.mkdir()
shutil.copytree(src/'src',dest/'src',ignore=shutil.ignore_patterns('__pycache__'))
sys.path.insert(0,str(dest/'src'))
import bridge
assert bridge.DEFAULT_GOLLY_VERSION=='5.0'
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
assert sha(bridge.BGOLLY)=='c63c713f83ad3a605ac09d1ae826f448fb6460ae584f568c05b89438db3551b9'
assert sha(bridge.__file__)=='70103084b4e97f924ac3c6d4ef493f5ce0e7e7d6d4a4d5cfc2eff81a581bd486'
def state(word,head,board,steps):
    cells=[[x,y,c]for (x,y),c in sorted(board.items(),key=lambda kv:kv[0][::-1])]
    return bridge.normalise(dict(format=bridge.FORMAT,rule=word,step=steps,head=[*head,1],cells=cells))
def candidates():
    for row in rows(out/'family.csv'):
        s,seed,target,k=verify(row)
        for length in (7,8):
            word=PREFIX[:length]
            if (word*k)[:k]==PREFIX[:k]:
                yield row['source'],word,s,seed
    for i in (6,255,550,40320,40323):
        word=PREFIX[:7]
        obj=sample(i,word,out/'spliced/orders.txt.gz')
        assert obj['uses_added_line']
        yield 'extra-'+str(i),word,obj['turns'],{(x,y):c for x,y,c in obj['cells']}
n=0
with (out/'golly.csv').open('w',newline='')as f:
    writer=csv.writer(f,lineterminator='\n')
    writer.writerow(['source','word','period','step','x','y','heading','nonzero','seed_sha256','state_sha256','result'])
    for name,word,s,seed in candidates():
            t=2*len(s)+len(s)//3
            initial=state(word,(0,0,0),seed,0)
            head,board=play(s,seed,word,t)
            expected=state(word,head,board,t)
            for attempt in range(4):
                deadline=time.monotonic()+1800
                while bridge.pressure() not in (None,1):
                    if time.monotonic()>deadline:raise RuntimeError('Persistent host memory pressure')
                    time.sleep(5)
                result,actual=bridge.run_golly(initial,t,dest/'runs'/name/word/str(attempt))
                if result['status']=='PASS':break
                print('Retry after blocked endpoint',result.get('reason'),flush=True)
                if 'memory pressure'not in result.get('reason',''):break
            assert result['status']=='PASS'and bridge.compare(expected,actual)['status']=='PASS'
            assert expected==actual
            n+=1
            writer.writerow([name,word,len(s),t,*head,len(board),bridge.digest(initial),bridge.digest(actual),'PASS'])
            if n%20==0:print('Matched',n,flush=True)
assert n==168
print('All 168 Golly states matched')
