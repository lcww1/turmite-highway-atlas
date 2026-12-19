"""A finite binary family, indexed by all seven choices in their original order."""
from pathlib import Path
from ledger1292 import table
import sys
def source(d,trial=False):
    dataset=table(d/'group.csv')+table(d/'extra.csv')
    words=sorted(dataset[:2] if trial else dataset,key=lambda r:r['rule'])
    if not trial:assert len(words)==128
    anchors={}
    def name(q):return 'Meet'+q['source'][5:]
    s='import Exchange\n'+''.join('import '+name(q)+'\n'for q in words)+"""
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace SevenBits
deriving instance DecidableEq for Grid

def stem := Meet4232.witness.turns.take 301
theorem width : stem.length = 301 := by decide +kernel

theorem liftCounts (w v : Word) (T B : Nat) (z : State)
    (h : orbit w T = z) (cell : z.cell = (8,-20)) (heading : z.heading = .south)
    (size : w.turns.length = B+1) (c : ∀ p, FreeTurn.count w p T ≤ B)
    (e : Agrees w v B) : Exchange.At v T (8,-20) .south z.symbols := by
  obtain ⟨a,b,f⟩ := same_history (Balance.covered c) e
  constructor
  · rw [← a,h,cell]
  · rw [← b,h,heading]
  · intro p
    have r := FreeTurn.symbol w p T
    have r' := c p
    rw [h,size,Nat.mod_eq_of_lt (by omega)] at r
    exact (f p).symm.trans r.symm

"""
    for q in words:
        t=int(q['time']);m=name(q);b=int(q['threshold'])
        if t not in anchors:anchors[t]=(m,b)
        assert b==anchors[t][1]
    for t,(m,b) in sorted(anchors.items()):
        s+=f"""noncomputable def stop{t} := Carrier.stop {b+1} {m}.schedule grid{m}
theorem time{t} : stop{t}.clock = {t} := by decide +kernel
"""
    s+='\nnoncomputable def tape : Nat → Tape\n'
    for t in sorted(anchors):s+=f'  | {t} => (Carrier.state {38 if t in (175196,182092)else 36} stop{t}).symbols\n'
    s+='  | _ => fun _ => 0\n'
    for q in words:
        m=name(q);t=int(q['time']);b=int(q['threshold'])
        s+=f"""
theorem at{m} : Exchange.At {m}.witness {t} (8,-20) .south (tape {t}) := by
  have h := Carrier.from_blank {m}.valid {m}.blank_chain
  have eq : Carrier.stop {b+1} {m}.schedule grid{m} = stop{t} := by decide +kernel
  rw [eq,time{t}] at h
  exact liftCounts {m}.rule _ {t} {b} _ h (by decide +kernel) (by decide +kernel)
    (Lift.length _ _) {m}.bounded (CheckPrefix.sound (by decide +kernel))
"""
    s+="""
def Works (xs : List Rotor) : Prop :=
  ∃ (w : Word) (T : Nat), w.turns = stem ++ xs ∧ Primitive w ∧ T ≤ 182092 ∧
    Exchange.At w T (8,-20) .south (tape T) ∧
    RawEntry w Meet4232.split T Meet4232.frame ∧
    Highway (fun i => orbit w (T+i)) 1212 (2,-2)
"""
    if trial:
        s+='theorem sample : Works [.left,.left,.left,.left,.left,.left,.left] := by\n'
        words=words[:1]
    else:
        s+='theorem every (a b c d e f g : Rotor) : Works [a,b,c,d,e,f,g] := by\n'
        s+='  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g\n'
    for q in words:
        m=name(q)
        s+=f"""  · exact ⟨{m}.witness,{q['time']},by decide +kernel,{m}.primitive,by decide,
       at{m},{m}.transferred.1,{m}.least⟩
"""
    return s+'\n#print axioms '+('sample'if trial else 'every')+'\nend SevenBits\n'
if __name__=='__main__':Path('SevenBits.lean').write_text(source(Path(sys.argv[1])))
