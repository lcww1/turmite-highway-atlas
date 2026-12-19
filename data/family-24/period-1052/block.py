from pathlib import Path
import csv,sys,re
def source(d,r):
    P,Q,T=map(int,[r['period'],r['exclude'],r['T']])
    drift='(-4,-4)' if P==3912 else '(2,-2)'
    name='Snap'+str(P)
    B=len(r['rule'])
    o=int(re.search('begin_state .*?Carrier.state ([0-9]+)',(d/(name+'.lean')).read_text())[1])
    return f'''import Shield
import {name}

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
namespace Block{P}
open {name}
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rays : Shield.check {drift} {o} {P} 72 cells first half finalGrid = true := by decide +kernel

/-- Agreement uses the first {B} unwrapped letters of the cyclic spelling. -/
theorem permanent (v : Word) (agree : Agrees rule v {B}) :
    Highway (fun i => orbit v ({T}+i)) {P} {drift} ∧
    ∀ t, FreeTurn.count v (orbit v t).cell t < {B} :=
  Shield.protect (D:={drift}) (P:={P}) (T:={T}) (by decide) (by decide)
    (by rw [rule,Lift.length]; decide)
    bounded begin_state half_state end_state rays agree

theorem blocked (v : Word) (agree : Agrees rule v {B}) (t : Nat) (d : Cell) :
    ¬ PathFrom (orbit v) t {Q} d :=
  Shield.excludes (D:={drift}) (T:={T}) (P:={P}) (permanent v agree).1 (by intro z; dsimp; omega) t d

#print axioms rays
#print axioms permanent
#print axioms blocked
end Block{P}
'''
if __name__=='__main__':
    d=Path(sys.argv[1])
    for q in csv.DictReader((d/'obstructions.csv').open()):
        Path('Block'+q['period']+'.lean').write_text(source(Path('.'),q))
