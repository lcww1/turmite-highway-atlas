"""Generate explicit universal length proofs for the ten small orders."""
from pathlib import Path
import sys
import subprocess
import small


def bounds(w,t):
    x=y=h=x0=y0=x1=y1=0
    g={}
    for _ in range(t):
        j=g.get((x,y),0)
        g[x,y]=j+1
        x0,y0,x1,y1=min(x,x0),min(y,y0),max(x,x1),max(y,y1)
        h=(h+(1 if w[j%len(w)]=='R' else -1))%4
        x+=[0,1,0,-1][h]
        y+=[1,0,-1,0][h]
    return (x0,y0,x1-x0+1,y1-y0+1)


def cases(src):
    cache=small.rows(src,'prefixes.csv')
    best={}
    for r in cache:
        n=int(r['n'])
        if n not in (5,6):continue
        d=tuple(int(r[j]) for j in 'abc')
        e=tuple(i-j for i,j in zip((n-5,n-4,n-2),d))
        k=(n,min(d,e))
        if k not in best or int(r['B'])<int(best[k]['B']):
            best[k]=r
    assert len(best)==10
    return [best[k] for k in sorted(best)]


def script(r):
    n=int(r['n'])
    B,T=int(r['B']),int(r['time'])
    w=(r['rule']*B)[:B]+'L'*B
    _,_,_,_,o,_=small.datum(w,T)
    x,y,width,height=bounds(w,T)
    old,text=small.script(dict(r,rule=w,certified_from=T,path=T,dx=0,dy=0))
    name='Order'+str(n)+'x'+str(B)
    body=text.split('theorem traversal')[0].replace(old,name)
    body='import TurmiteLean.Completion\n'+body
    body+=f'''open Balance Reachability

theorem mass : Balance.test ⟨{x},{y},{width},{height}⟩ {B} {o} {T}
    (Carrier.stop {2*B} schedule grid{name}) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p {T} ≤ {B} :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule {B} (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : {B} ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split {T} frame ∧
      Highway (fun i => orbit v ({T}+i)) (Lift.period {n-2}) (twice frame.unit) :=
  Completion.every (B:={B}) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end {name}
'''
    return name,body


if __name__=='__main__':
    assert __debug__
    for r in cases(sys.argv[1]):
        name,text=script(r)
        if sys.argv[2:] and name not in sys.argv[2:]:continue
        src=Path(name+'.lean')
        log=Path(name+'.log')
        if src.with_suffix('.olean').is_file() and src.is_file() and src.read_text()==text and log.is_file() and log.read_text().count("depends on axioms")==2 and "error" not in log.read_text():continue
        src.write_text(text)
        with log.open('w') as f:
            subprocess.run(['lake','env','lean','-s','262144',src,'-o',src.with_suffix('.olean')],stdout=f,stderr=subprocess.STDOUT,check=True)
        print(name,"verified",flush=True)
