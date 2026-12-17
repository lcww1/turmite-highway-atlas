"""Generate the five theorem modules from the archived literal words and splits."""
from parts import *
from concurrent.futures import ThreadPoolExecutor

def make(job):
    m,k,w,r=job
    parts=(k+STRIDE-1)//STRIDE
    folder=Path(f'proposals/{m}')
    stamp,x,y,h,bottom,top,_,_=map(int,(folder/'head.txt').read_text().split())
    assert stamp==int(r['certified_from'])
    bound=(top-y if h in (0,1) else y-bottom)+8
    imports=[]
    for i in range(parts):
        name=stem(m,i)
        assert Path(name+'.lean').read_text()==header(m,k,w,i)
        assert digest(Path(name+'.olean'))==Path(name+'.ok').read_text().strip()
        imports.append('import '+name.replace('/','.'))
    n=int(r['n'])
    rs=[i for i,ch in enumerate(w) if ch=='R']
    vals=','.join(r[key] for key in 'abcABC')
    direction=['west','north','east','south'][h]
    return '\n'.join(['import TurmiteLean.CarrierJoin',*imports])+f'''

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#last_grid end{m} p{m}part{parts-1}
#join_carrier joined{m} p{m}part {parts}

namespace Carrier{m}
def rs : List Nat := {rs}
def rule := Lift.literal {m-1} rs
def schedule := 0x{table(w):x}
def split : Second.Split {n-2} := ⟨{vals},rfl,rfl,rfl⟩
def frame : Frame := ⟨({x},{y}),.{direction}⟩

theorem valid : Carrier.Law rule {m} schedule :=
  Lift.checked (k:={m-1}) (rs:=rs) (by decide +kernel)
theorem prefix_agrees : Lift.Compatible {n-2} rule :=
  Lift.compatible (k:={m-1}) (rs:=rs) (by decide +kernel)

theorem blank_chain : Carrier.Chain {m} schedule {k} (start {OFF[m]}) end{m} := joined{m}

theorem checked_grid : Lift.gate {m} {bound} {OFF[m]} frame split {stamp}
    (Carrier.stop {m} schedule end{m}) = true := by decide +kernel

theorem entered : Lift.Entry rule {stamp} frame split :=
  Lift.gate_entry valid blank_chain checked_grid

theorem traversal : Lift.actions rule {stamp} (Lift.period {n-2}) = turns split :=
  Lift.order (m:={n-2}) (d:=split) (F:=frame) (w:=rule) (T:={stamp}) entered prefix_agrees

theorem least : Highway (fun i => orbit rule ({stamp}+i)) {r["period"]} ({r["dx"]},{r["dy"]}) :=
  Lift.carried (m:={n-2}) (d:=split) (F:=frame) (w:=rule) (T:={stamp}) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Carrier{m}
'''

def check(job):
    m=job[0]
    src=Path(f'Carrier{m}.lean')
    src.write_text(make(job))
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    with src.with_suffix('.log').open('w') as f:
        subprocess.run([lean,'-s','262144',src],env=env(),stdout=f,stderr=subprocess.STDOUT,check=True)
    print(src.read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    assert __debug__
    for job in data(sys.argv[1]):
        if not sys.argv[2:] or str(job[0]) in sys.argv[2:]:
            check(job)
