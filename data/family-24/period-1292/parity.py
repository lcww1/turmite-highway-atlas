"""A closed formula for the certified entrance clock on four parity classes."""
from pathlib import Path
from ledger1292 import table
import sys
def source(d):
    s="""import SevenBits
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability SevenBits
namespace ParityClass
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bit (xs : List Rotor) (i : Nat) := (xs.take i).count .left % 2
def weight (xs : List Rotor) := ((List.range 6).map fun i => bit xs (i+1)).sum
def predict (xs : List Rotor) : Nat :=
  match weight xs, bit xs 7 with
  | 2,0 => 161312
  | 2,1 => 163192
  | 3,0 => 161220
  | 3,1 => 161204
  | _,_ => 0

def Match (xs : List Rotor) : Prop :=
  let t := predict xs
  ∃ w : Word, w.turns = stem ++ xs ∧ Primitive w ∧
    Exchange.At w t (8,-20) .south (tape t) ∧
    RawEntry w Meet4232.split t Meet4232.frame ∧
    Highway (fun i => orbit w (t+i)) 1212 (2,-2)

theorem four (a b c d e f g : Rotor) (h : predict [a,b,c,d,e,f,g] ≠ 0) :
    Match [a,b,c,d,e,f,g] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g
"""
    for q in sorted(table(d/'cube.csv'),key=lambda q:int(q['id'])):
        if int(q['weight']) not in (2,3):
            s+='  · exact (h rfl).elim\n'
        else:
            m=q['module']
            s+=f"""  · exact ⟨{m}.witness,by decide +kernel,{m}.primitive,
       at{m},{m}.transferred.1,{m}.least⟩
"""
    return s+'\n#print axioms four\nend ParityClass\n'
if __name__=='__main__':Path('ParityClass.lean').write_text(source(Path(sys.argv[1])))
