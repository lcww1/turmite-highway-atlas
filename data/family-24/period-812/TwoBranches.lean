import SearchTree
import SecondRead

/-! Split once, then apply the two exact next-read clocks. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.TwoBranches
open Reachability Lift Frontier FreeTurn Itinerary SearchTree
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {w v : Word} {n k T U B : Nat}

def second (n : Nat) : Rotor → Nat
  | .left => 372*n-279
  | .right => 288*n-235

def fuel (n U : Nat) (r : Rotor) := (U-second n r+3)/4

theorem width_after (c : Covers w T B) :
    width w U ≤ B+(U-T+3)/4 := by
  have bound (p : Cell) : FreeTurn.count w p T ≤ B := by
    induction T with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [FreeTurn.count]
      split
      · next e => subst p;exact c i (by omega)
      · simpa using ih (fun j hj => c j (by omega))
  have later (p : Cell) (k : Nat) : FreeTurn.count w p (T+4*k) ≤ B+k := by
    induction k with
    | zero => simpa using bound p
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact Nat.le_trans (ClockBound.four _ _ _) (Nat.succ_le_succ ih)
  apply covers_iff.mp
  intro i hi
  let p := (orbit w i).cell
  have z := ClockBound.mono w p (i:=i+1) (j:=T+4*((U-T+3)/4)) (by omega)
  have y : FreeTurn.count w p (i+1) = FreeTurn.count w p i + 1 := by simp [FreeTurn.count,p]
  rw [y] at z
  exact Nat.le_trans z (later p _)

theorem split_bound (h : 7 ≤ n) (c : Compatible (n-2) w) (U : Nat) :
    width w U ≤ limit (n-2)+1+fuel n U (letter w (limit (n-2))) := by
  unfold fuel
  apply width_after
  cases e : letter w (limit (n-2)) with
  | left => exact (NextFree.second_left n h c e).1
  | right => exact (NextFree.second_right n h c e).1

def branch (n U : Nat) (r : Rotor) :=
  let b := limit (n-2)
  grow U (fuel n U r) (child (word (n-2)) b (by unfold b limit;omega) r)
    (b+1) (by omega)

theorem find (h : 7 ≤ n) (c : Compatible (n-2) w) (U : Nat) :
    ∃ z ∈ branch n U (letter w (limit (n-2))), Agrees w z (limit (n-2)+1) ∧
       Agrees w z (width w U) := by
  let b := limit (n-2)
  have pos : 0 < b := by unfold b limit;omega
  apply cover _ _ (split_bound h c U)
  intro i hi
  by_cases e : i=b
  · subst i;exact atFork _ _ _ _
  have l : i < b := by omega
  have g : letter (word (n-2)) i = letter w i := by
    rw [letter,word_length];exact (c i l).symm
  exact (Completion.keeps _ pos 1 _ i l).symm.trans g

theorem two_histories (h : 7 ≤ n) (c : Compatible (n-2) w) (d : Compatible (n-2) v)
    (lo : 268*n-231 < U) (hi : U ≤ 288*n-235) :
    (∀ i < U, actual w i = actual v i) ↔ letter w (limit (n-2)) = letter v (limit (n-2)) := by
  constructor
  · intro e
    have x := e _ lo
    obtain ⟨_,a,_,b,_⟩ := first_general n h c
    obtain ⟨_,f,_,g,_⟩ := first_general n h d
    rw [actual,actual,a,f,b,g] at x
    exact x
  · intro same
    have z := split_bound h c U
    unfold fuel at z
    have r0 : ∀ r, U ≤ second n r := by
      intro r;cases r <;> simp only [second] <;> omega
    rw [Nat.sub_eq_zero_of_le (r0 _)] at z
    apply exact_prefix.mpr
    intro i l
    by_cases r : i = limit (n-2)
    · subst i;exact same
    have q : i < limit (n-2) := by omega
    exact (c i q).trans (d i q).symm

#print axioms split_bound
#print axioms find
#print axioms two_histories
end TurmiteLean.Highways.SingleRight.Second.Atlas.TwoBranches
