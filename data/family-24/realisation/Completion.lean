import TurmiteLean.Balance

/-! A finite prefix of length B has a primitive completion at every
length strictly greater than B. Only the last free letter may need to
change from L to R. If the prefix itself is primitive, B also works. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Completion
open Reachability FreeTurn

variable {B M m T : Nat} {w v : Word} {d : Split m} {F : Frame}

/-- Two words that differ in the final position cannot both be proper powers. -/
theorem one_primitive (u : w.turns.length = M+1) (z : v.turns.length = M+1)
    (a : Agrees w v M) (b : letter w M ≠ letter v M) : Primitive w ∨ Primitive v := by
  by_cases h : Primitive w
  · exact Or.inl h
  right
  intro q hq lq eq
  apply h
  intro p hp lp ep
  have left : letter w M = letter v (M-p) := by
    have e := ep (M-p)
    rw [Nat.sub_add_cancel (by omega)] at e
    exact e.symm.trans (a _ (by omega))
  have right : letter w (M-q) = letter v M := by
    have e := eq (M-q)
    rw [Nat.sub_add_cancel (by omega)] at e
    exact (a _ (by omega)).trans e
  apply b
  by_cases same : p = q
  · subst q
    exact left.trans ((a _ (by omega)).symm.trans right)
  have small : p+q ≤ M := by omega
  have f := eq (M-(p+q))
  have g := ep (M-(p+q))
  rw [show M-(p+q)+q = M-p by omega] at f
  rw [show M-(p+q)+p = M-q by omega] at g
  exact left.trans (f.symm.trans ((a _ (by omega)).symm.trans (g.trans right)))

def make (w : Word) (B : Nat) (h : 0 < B) (r : Nat) (last : Rotor) : Word :=
  ⟨(List.range (B+r)).map (fun j =>
    if j < B then letter w j else if j+1 = B+r then last else .left),
    by intro e;have t := congrArg List.length e;simp at t;omega⟩

theorem length (w : Word) (h : 0 < B) (r : Nat) (last : Rotor) :
    (make w B h r last).turns.length = B+r := by simp [make]

theorem get (w : Word) (h : 0 < B) (r : Nat) (last : Rotor) {j : Nat} (hj : j < B+r) :
    letter (make w B h r last) j =
      if j < B then letter w j else if j+1 = B+r then last else .left := by
  rw [letter,length,Nat.mod_eq_of_lt hj]
  simp [make,hj]

theorem keeps (w : Word) (h : 0 < B) (r : Nat) (last : Rotor) :
    Agrees w (make w B h r last) B := by
  intro j hj
  rw [get _ _ _ _ (by omega),ite_eq_left hj]

theorem extra (w : Word) (h : 0 < B) (r : Nat) :
    Primitive (make w B h (r+1) .left) ∨ Primitive (make w B h (r+1) .right) := by
  apply one_primitive (M:=B+r) (length _ h _ _) (length _ h _ _)
  · intro j hj
    rw [get _ _ _ _ (by omega),get _ _ _ _ (by omega)]
    simp [show j+1 ≠ B+(r+1) by omega]
  · rw [get _ _ _ _ (by omega),get _ _ _ _ (by omega)]
    simp [show ¬ B + r < B by omega,Nat.add_assoc]

/-- Direct check over all possible short cyclic shifts. -/
def check (w : Word) : Bool :=
  (List.range (w.turns.length/2)).all fun i =>
    (List.range w.turns.length).any fun j => decide (letter w j ≠ letter w (j+(i+1)))

theorem checked {v : Word} (a : check v = true) : Primitive v := by
  intro q pos lo per
  simp only [check,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at a
  obtain ⟨j,_,b⟩ := a (q-1) (by omega)
  rw [Nat.sub_add_cancel pos] at b
  exact b (per j)

theorem transfer (a : RawEntry w d T F) (c : Lift.Compatible m w) (k : limit m ≤ B)
    (l : Covers w T B) (h : 0 < B) (r : Nat) (last : Rotor)
    (p : Primitive (make w B h r last)) :
    ∃ v : Word, v.turns.length = B+r ∧ Primitive v ∧
      AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) (Lift.period m) (twice F.unit) := by
  have ⟨a',c'⟩ := extend a c k l (keeps w h r last)
  exact ⟨_,length w h r last,p,Reachability.realised a'.lift c',Lift.carried a'.lift c'⟩

theorem every_longer (a : RawEntry w d T F) (c : Lift.Compatible m w) (k : limit m ≤ B)
    (l : Covers w T B) (r : Nat) :
    ∃ v : Word, v.turns.length = B+(r+1) ∧ Primitive v ∧
      AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) (Lift.period m) (twice F.unit) := by
  have pos : 0 < B := by unfold limit at k;omega
  rcases extra w pos r with p | p
  · exact transfer a c k l pos (r+1) .left p
  · exact transfer a c k l pos (r+1) .right p

theorem every (a : Lift.Entry w T F d) (c : Lift.Compatible m w)
    (u : ∀ p, FreeTurn.count w p T ≤ B) (k : limit m ≤ B)
    (l : B < w.turns.length) (h : 0 < B)
    (base : check (make w B h 0 .left) = true) (M : Nat) (lo : B ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) (Lift.period m) (twice F.unit) := by
  have e := Balance.raw a u k l
  have f := Balance.covered u
  obtain ⟨r,hr⟩ : ∃ r, M = B+r := ⟨M-B,by omega⟩
  rw [hr]
  cases r with
  | zero => exact transfer e c k f h 0 .left (checked base)
  | succ r => exact every_longer e c k f r

end TurmiteLean.Highways.SingleRight.Second.Atlas.Completion
