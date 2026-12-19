from pathlib import Path
import csv,sys

def source(d):
    out="""import Block788
import Block844
import Block3912
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Competing
set_option maxRecDepth 200000
set_option maxHeartbeats 0
"""
    for q in csv.DictReader((d/'competing.csv').open()):
        p=q['period'];w=q['rule'];t=q['time']
        out+=f"""
def rule{p} := Lift.literal {len(w)-1} {[j for j,c in enumerate(w)if c=='R']}

theorem exact{p} : Primitive rule{p} ∧
    Highway (fun i => orbit rule{p} ({t}+i)) {p} ({q['dx']},{q['dy']}) :=
  ⟨Completion.checked (by decide +kernel),
   (Block{p}.permanent rule{p} (CheckPrefix.sound (by decide +kernel))).1⟩
#print axioms exact{p}
"""
    return out+'end Competing\n'
if __name__=='__main__':Path('Competing.lean').write_text(source(Path(sys.argv[1])))
