"""Generate the finite reduction for both phases and for the payload theorem."""
from pathlib import Path
import sys,csv
def join(src):
    rows=list(csv.DictReader((src/'fixed13.csv').open()))
    assert [int(r['order'])for r in rows]==list(range(540))
    bound=max(int(r['threshold'])for r in rows)
    s='import OneGate\n'+''.join(f'import Ref13x{i:03}\n'for i in range(540))+"""
/-! All 1080 phases at reference thirteen. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace All972
set_option maxHeartbeats 128000000
set_option maxRecDepth 15000

def HasOrder (d : Second.Split 11) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 972 (twice F.unit)

def Free (d : Second.Split 11) (k : Nat) :=
  ∃ (e : Second.Split 11) (T : Nat) (F : Frame),
    Same (turns d) (turns e) ∧ Diversity.Many e T F {bound} k

theorem useOrder {d e : Second.Split 11} {w : Word} {T : Nat} {F : Frame} {M k : Nat}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 11) (twice F.unit))
    (c : RawEntry w e T F) (l : Lift.Compatible 11 w)
    {B : Nat} (u : ∀ p, FreeTurn.count w p T ≤ B) (j : B ≤ {bound}) :
    HasOrder d M ∧ Free d k := by
  have z : Covers w T {bound} := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  refine ⟨?_, e,T,F,(same_iff d e).mpr a,Diversity.many c l (by decide) z k⟩
  obtain ⟨v,len,p,walk,_⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

/-- Order 499 wraps in the last two ranks. Check both shorter lengths. -/
def word337 := Lift.literal 336 """+str([i for i,z in enumerate(rows[499]['rule'])if z=='R'])+"""

theorem every499 (M : Nat) (size : 336 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
    AlignedWalk v Ref13x499.split 137531 Ref13x499.frame ∧
    Highway (fun i => orbit v (137531+i)) (Lift.period 11) (twice Ref13x499.frame.unit) := by
  rcases (show M = 336 ∨ M = 337 ∨ 338 ≤ M by omega) with k | k | k
  · subst M
    exact ⟨Ref13x499.witness, by rw [Ref13x499.witness,Lift.length],
      Ref13x499.primitive, Ref13x499.aligned, Ref13x499.least⟩
  · subst M
    have a : Agrees Ref13x499.rule word337 338 := CheckPrefix.sound (by decide +kernel)
    obtain ⟨e,u⟩ := Reachability.extend Ref13x499.origin Ref13x499.prefix_agrees
      (by decide) (Balance.covered Ref13x499.bounded) a
    exact ⟨word337, by rw [word337,Lift.length], Completion.checked (by decide +kernel),
      Reachability.realised e.lift u, Lift.carried e.lift u⟩
  · exact Ref13x499.every M k

#print axioms every499

theorem both (d : Second.Split 11) (M k : Nat) (size : 336 ≤ M) :
    HasOrder d M ∧ Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=8-a := by omega
    have b1 : B=9-b := by omega
    have c1 : C=11-c := by omega
    subst A B C
"""
    for v,n in zip('abc',[9,10,12]):
        s+='    have h'+v+' : '+' ∨ '.join(v+' = '+str(j)for j in range(n))+' := by omega\n'
    s+='    '+' <;>\n      '.join('rcases h'+v+' with '+' | '.join(['rfl']*n)for v,n in zip('abc',[9,10,12]))+'\n'
    for j in range(1080):
        i=min(j,1079-j)
        q=rows[i]
        phase=int(q['a'])*120+int(q['b'])*12+int(q['c'])
        assert min(phase,1079-phase)==i
        label=f'Ref13x{i:03}'
        use="every499" if i==499 else label+".every"
        s+=f"""    · exact useOrder (e:={label}.split) (Or.{'inl' if phase==j else 'inr'} rfl)
        ({use} M (by omega)) {label}.origin {label}.prefix_agrees
        {label}.bounded (by decide)
"""
    return (s+"""
theorem every_order (d : Second.Split 11) (M : Nat) (h : 336 ≤ M) : HasOrder d M :=
  (both d M 0 h).1

theorem any_payload (d : Second.Split 11) (k : Nat) : Free d k :=
  (both d {bound} k (by decide)).2

#print axioms every_order
#print axioms any_payload
end All972
""").replace("{bound}",str(bound))
if __name__=='__main__':Path("All972.lean").write_text(join(Path(sys.argv[1])))
