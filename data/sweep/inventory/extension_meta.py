from pathlib import Path
import sys,hashlib,collections
work,out=map(Path,sys.argv[1:])
w,p,dx,dy,path,pose,full,x,y,h=(out/'literal-candidate.txt').read_text().split()
assert w=='LLRLRRLRRRLLLLLLL' and int(p)==320374420 and abs(int(dx))==abs(int(dy))==19320
mir=(out/'mirror-candidate.txt').read_text().split()
assert mir[0]==w.translate(str.maketrans('LR','RL'))
assert list(map(int,mir[1:]))==[int(p),-int(dx),int(dy),int(path),int(pose),int(full),-int(x),int(y),(-int(h))%4]
(work/'seventeen.in').write_text(' '.join([w,p,dx,dy,path,pose,full,'130123','3645660','extension'])+'\n')
with (work/'U-reads.bin').open('rb') as f:
    f.seek(int(path)-1)
    approach=f.read(int(full)-int(path)+1)
    x=int(x);y=int(y);h=int(h)
    for b in approach:
        h=(h+(1 if w[b]=='R' else -1))%4
        x+=[0,1,0,-1][h];y+=[1,0,-1,0][h]
    raw=f.read(int(p))
    assert len(raw)==int(p) and max(raw)<len(w)
    (work/'seventeen.bin').write_bytes(raw)
    print('At full entrance',x,y,h)
    (work/'seventeen.meta').write_text(f'{w} {p} {dx} {dy} {x} {y} {h} -1\n')
    print('Physical-period SHA-256',hashlib.sha256(raw).hexdigest())
