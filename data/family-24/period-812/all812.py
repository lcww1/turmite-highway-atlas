"""Generate the finite reduction for both phases and for the payload theorem."""
from pathlib import Path
import sys,csv
def join(src):
    rows=list(csv.DictReader((src/'fixed11.csv').open()))
    assert [int(r['order'])for r in rows]==list(range(280)) and max(int(r['threshold'])for r in rows)==192
    s='import OneGate\n'+''.join(f'import Order{i:03}\n'for i in range(280))+"""
/-! All 560 phases at reference eleven. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace All812
set_option maxHeartbeats 64000000
set_option maxRecDepth 15000

def HasOrder (d : Second.Split 9) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 812 (twice F.unit)

def Free (d : Second.Split 9) (k : Nat) :=
  ∃ (e : Second.Split 9) (T : Nat) (F : Frame),
    Same (turns d) (turns e) ∧ Diversity.Many e T F 192 k

theorem useOrder {d e : Second.Split 9} {w : Word} {T : Nat} {F : Frame} {M k : Nat}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 9) (twice F.unit))
    (c : RawEntry w e T F) (l : Lift.Compatible 9 w)
    {B : Nat} (u : ∀ p, FreeTurn.count w p T ≤ B) (j : B ≤ 192) :
    HasOrder d M ∧ Free d k := by
  have z : Covers w T 192 := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  refine ⟨?_, e,T,F,(same_iff d e).mpr a,Diversity.many c l (by decide) z k⟩
  obtain ⟨v,len,p,walk,_⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

theorem both (d : Second.Split 9) (M k : Nat) (size : 192 ≤ M) :
    HasOrder d M ∧ Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=6-a := by omega
    have b1 : B=7-b := by omega
    have c1 : C=9-c := by omega
    subst A B C
"""
    for v,n in zip('abc',[7,8,10]):
        s+='    have h'+v+' : '+' ∨ '.join(v+' = '+str(j)for j in range(n))+' := by omega\n'
    s+='    '+' <;>\n      '.join('rcases h'+v+' with '+' | '.join(['rfl']*n)for v,n in zip('abc',[7,8,10]))+'\n'
    for j in range(560):
        i=min(j,559-j)
        q=rows[i]
        phase=int(q['a'])*80+int(q['b'])*10+int(q['c'])
        assert min(phase,559-phase)==i
        label=f'Order{i:03}'
        s+=f"""    · exact useOrder (e:={label}.split) (Or.{'inl' if phase==j else 'inr'} rfl)
        ({label}.every M (by omega)) {label}.origin {label}.prefix_agrees
        {label}.bounded (by decide)
"""
    return s+"""
theorem every_order (d : Second.Split 9) (M : Nat) (h : 192 ≤ M) : HasOrder d M :=
  (both d M 0 h).1

theorem any_payload (d : Second.Split 9) (k : Nat) : Free d k :=
  (both d 192 k (by decide)).2

#print axioms every_order
#print axioms any_payload
end All812
"""
if __name__=='__main__':Path("All812.lean").write_text(join(Path(sys.argv[1])))
