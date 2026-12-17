"""Generate and check a short blank proof, without intermediate files."""
from collections import Counter
from parts import *

def datum(s,t):
    dx,dy=[0,1,0,-1],[1,0,-1,0]
    x=y=h=r=xmin=ymin=ymax=0
    g=Counter()
    for _ in range(t):
        c=g[x,y]
        g[x,y]=(c+1)%len(s)
        b=s[c]=='R'
        r+=b; h=(h+1 if b else h+3)%4
        x+=dx[h];y+=dy[h]
        xmin=min(x,xmin);ymin=min(ymin,y);ymax=max(y,ymax)
    assert s[g[x,y]]=='R'
    return x,y,h,r,4-xmin,(ymax-y if h in [0,1] else y-ymin)+12

def script(r):
    n=int(r.get('n',6))
    w=r['rule']
    m=len(w)
    t=int(r['certified_from'])
    x,y,h,count,o,b=datum(w,t)
    triple=tuple(int(r[i]) for i in 'abc')
    other=tuple(a-k for a,k in zip((n-5,n-4,n-2),triple))
    nums=','.join(str(v) for v in triple+other)
    orientation=['west','north','east','south'][h]
    holes=[i for i,a in enumerate(w) if a=='R']
    name='Small'+str(m)+'x'+str(r['path'])
    return name,f'''import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part run{name} {m} 0x{table(w):x} {o} "" 16384 {count}
#last_grid grid{name} run{name}

namespace {name}
def rule := Lift.literal {m-1} {holes}
def split : Second.Split {n-2} := ⟨{nums},rfl,rfl,rfl⟩
def frame : Frame := ⟨({x},{y}),.{orientation}⟩
def schedule := 0x{table(w):x}

theorem valid : Carrier.Law rule {m} schedule :=
  Lift.checked (k:={m-1}) (rs:={holes}) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible {n-2} rule :=
  Lift.compatible (k:={m-1}) (rs:={holes}) (by decide +kernel)

theorem blank_chain : Carrier.Chain {m} schedule {count} (start {o}) grid{name} := run{name}

theorem grid : Lift.gate {m} {b} {o} frame split {t}
    (Carrier.stop {m} schedule grid{name}) = true := by decide +kernel

theorem entered : Lift.Entry rule {t} frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule {t} (Lift.period {n-2}) = turns split :=
  Lift.order (m:={n-2}) (d:=split) (F:=frame) (w:=rule) (T:={t}) entered prefix_agrees

theorem least : Highway (fun i => orbit rule ({t}+i)) {80*n-68} ({r["dx"]},{r["dy"]}) :=
  Lift.carried (m:={n-2}) (d:=split) (F:=frame) (w:=rule) (T:={t}) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end {name}
'''

def runsmall(r):
    name,text=script(r)
    src=Path(name+'.lean')
    log=Path(name+'.log')
    if src.exists() and src.read_text()==text and log.exists() and log.read_text().count('depends on axioms')==3 and 'error' not in log.read_text():return
    src.write_text(text)
    with log.open('w') as f:
        subprocess.run(['lake','env','lean','-s','131072',src],stdout=f,stderr=subprocess.STDOUT,check=True)
    print(name,'verified',flush=True)
if __name__=='__main__':
    assert __debug__
    for name in sys.argv[2:] or ['six.csv']:
        for r in rows(sys.argv[1],name):runsmall(r)
