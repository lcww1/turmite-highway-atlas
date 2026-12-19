"""Fixed-prefix sampling for reference nineteen. Always replay suggestions from blank."""
from pathlib import Path
import subprocess,sys,hashlib
W=Path('work')
def screen(p,seed,reps=128,limit=640000):
 if seed==191:limit=580000
 name=f'{p}{seed}'
 f=W/(name+'.heads')
 f.write_text((W/('p'+p+'n')).read_text()*reps)
 (W/'blank.mask').touch()
 with (W/(name+'.err')).open('w') as g:
    words=subprocess.check_output([W/'g19',str(limit),str(seed),'8192',f,W/'blank.mask','14' if seed==191 else '18'],text=True,stderr=g)
 with (W/(name+'.cpu')).open('w') as g:
    result=subprocess.check_output([W/'pair19','targets19.txt',str(limit)],input=''.join(w+'\n'for w in sorted(set(words.split()))),text=True,stderr=g)
 (W/(name+'.hits')).write_text(result)
 hits=[(len(s.split()[1]),int(s.split()[2]),int(s.split()[3]))for s in result.splitlines() if s.startswith('hit ')]
 print(p,seed,len(hits),sorted(hits)[:3],flush=True)
 return dict(parent=p,seed=seed,repetitions=reps,limit=limit,marks=len(words.split()),hits=len(hits),digest=hashlib.sha256(result.encode()).hexdigest())
if __name__=='__main__':
 for p in sys.argv[2:]:screen(p,int(sys.argv[1]))
