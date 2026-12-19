"""Generate parametric square-compressed proofs for the next three free reads."""
from ranks12 import *
def batches(n,r):
    (t,p,h),v=paths(n,r)
    assert t
    out=[];i=0
    while i<len(v):
        a=i
        while i<len(v) and v[i][0]=='L' and v[i][1]<6*n-3:i+=1
        q=(i-a)//4
        js=tuple((j+1)//n for _,j in v[a:a+4]) if q else ()
        rem=[]
        for c,j in v[a+q*4:i+1]:
            turn='.left' if c=='L' else '.right'
            rem.append(f'.fresh {j-(6*n-3)} {turn}' if j>=6*n-3 else f'{turn} {(j+1)//n}')
        out.append((q,js,rem));i+=1
    return (t,p,h),out
def plan(r,n):
    dat=[batches(k,r)for k in (n,n+1,n+2)]
    (t,p,h),(t1,p1,h1),(t2,p2,h2)=[a for a,b in dat]
    assert p==p1==p2 and h==h1==h2 and t1-t==t2-t1
    ops=[]
    for (q,j,a),(u,k,b),(v,l,c) in zip(*(b for a,b in dat),strict=True):
        assert a==b==c and u>=q and v-u==u-q and k==l and (j==k or q==0),(q,u,v,a,b,c,j,k,l)
        if u:ops.append('.squares ⟨'+str(q)+','+str(u-q)+'⟩ '+' '.join(map(str,k)))
        ops.extend(a)
    return dict(bits=r,base=n,slope=t1-t,subtract=n*(t1-t)-t,x=int(p.real),y=int(p.imag),heading={1j:'north',-1j:'south',1:'east',-1:'west'}[h],ops=ops)
def find(r):
    for n in range(7,21):
        try:return plan(r,n)
        except (AssertionError,ValueError):continue
    raise RuntimeError(r)
def emit(q):
    r=q['bits'];n=q['base'];s=q['slope'];d=q['subtract']
    ops=q['ops'];p=f"({q['x']},{q['y']})";h='.'+q['heading']
    body=',\n  '.join(', '.join(ops[i:i+5]) for i in range(0,len(ops),5))
    rs='['+','.join('.left' if a=='L' else '.right'for a in r)+']'
    return f"""import Indexed

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
open FreeTurn (Line limit)
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def script{r} : List Op := [
  {body}]

theorem checked{r} : check {rs} ⟨{n},1⟩ script{r} ⟨{n*s-d},{s}⟩ {p} {h} = true := by
  exact Indexed.sound (by decide +kernel)

theorem next{r} {{w : Word}} (n : Nat) (hn : {n} ≤ n) (c : Lift.Compatible (n-2) w)
    (free : ∀ j < {len(r)}, Reachability.letter w (limit (n-2)+j) = ({rs} : List Rotor)[j]?.getD .left) :
    First {rs} w (n-2) ({s}*n-{d}) {p} {h} := by
  have len : (⟨{n},1⟩ : Line).atK (n-{n}) = n-2+2 := by simp [Compression.Line.atK];omega
  have clk : (⟨{n*s-d},{s}⟩ : Line).atK (n-{n}) = {s}*n-{d} := by simp [Compression.Line.atK];omega
  rw [← clk]
  exact conclusion (f:={rs}) free c len checked{r}

#print axioms next{r}
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
"""
def allplans():
    for k in (2,3,4):
        for r in bits(k):yield find(r)
if __name__=='__main__':
    for q in allplans():
        print(q['bits'],q['base'],q['slope'],len(q['ops']))
        Path('Read'+q['bits']+'.lean').write_text(emit(q))
