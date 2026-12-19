import Frontier
import CheckPrefix

/-! A common free suffix for any bounded collection of blank histories.
The required data stop exactly at the last new departure rank. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Splice
open Lift FreeTurn Reachability Frontier Itinerary
set_option maxHeartbeats 3000000

structure History where
  m : Nat
  d : Second.Split m
  w : Word
  T : Nat
  F : Frame
  entry : RawEntry w d T F
  law : Compatible m w
  start : letter w 0 = .left

def used (a : History) := width a.w a.T - limit a.m
def free (a : History) (j : Nat) := letter a.w (limit a.m+j)
def fits (a : History) (s : Nat → Rotor) := ∀ j < used a, s j = free a j
def agreesOnOverlap (a b : History) := ∀ j < min (used a) (used b), free a j = free b j

/-- A longest record supplies a common suffix exactly when overlap is consistent. -/
theorem criterion (A : History → Prop) (b : History) (mem : A b)
    (longest : ∀ a, A a → used a ≤ used b) :
    (∃ s, ∀ a, A a → fits a s) ↔ ∀ a c, A a → A c → agreesOnOverlap a c := by
  constructor
  · rintro ⟨s,h⟩ a c x y j hj
    exact (h a x j (by omega)).symm.trans (h c y j (by omega))
  · intro h
    refine ⟨free b,fun a x j hj => h b a mem x j ?_⟩
    have := longest a x
    omega

def bit (a : History) (s : Nat → Rotor) (k j : Nat) :=
  if j < limit a.m then letter a.w j
  else if j < limit a.m+k then s (j-limit a.m) else .right

def join (a : History) (s : Nat → Rotor) (k r : Nat) : Word :=
  ⟨(List.range (limit a.m+k+r)).map (bit a s k), by
    intro e
    have z := congrArg List.length e
    simp [limit] at z <;> omega⟩

variable {a : History} {s : Nat → Rotor} {k r : Nat}

theorem length : (join a s k r).turns.length = limit a.m+k+r := by simp [join]
theorem get {j : Nat} (h : j < limit a.m+k+r) :
    letter (join a s k r) j = bit a s k j := by
  rw [letter,length,Nat.mod_eq_of_lt h]
  simp [join,h]

theorem exact_fit (size : used a ≤ k) :
    (∀ i < a.T, actual a.w i = actual (join a s k r) i) ↔ fits a s := by
  rw [exact_prefix]
  unfold used at size
  constructor
  · intro e j hj
    unfold used at hj
    have u := e (limit a.m+j) (by omega)
    rw [get (by omega)] at u
    simpa [free,bit,show limit a.m+j < limit a.m+k by omega] using u.symm
  · intro h j hj
    rw [get (by omega)]
    by_cases p : j < limit a.m
    · simp [bit,p]
    have u := h (j-limit a.m) (by unfold used;omega)
    simp [bit,p,show j < limit a.m+k by omega,u,free,
      Nat.add_sub_of_le (by omega : limit a.m ≤ j)]

/-- A long run of right turns works simultaneously for every record under the same bound. -/
theorem primitive (guard : limit a.m+k ≤ r) : Primitive (join a s k r) := by
  intro q hq hlen per
  rw [length] at hlen
  have l : 0 < limit a.m := by unfold limit;omega
  have z := per (limit a.m+k+r-q)
  rw [Nat.sub_add_cancel (by omega)] at z
  have wrap : letter (join a s k r) (limit a.m+k+r) = letter (join a s k r) 0 := by
    simp [letter,length]
  rw [wrap,get (by omega),get (by omega)] at z
  simp [bit,l,a.start,show ¬limit a.m+k+r-q < limit a.m by omega,
    show ¬limit a.m+k+r-q < limit a.m+k by omega] at z

theorem preserve (size : used a ≤ k) (match_s : fits a s) :
    RawEntry (join a s k r) a.d a.T a.F ∧
    AlignedWalk (join a s k r) a.d a.T a.F ∧
    Highway (fun i => orbit (join a s k r) (a.T+i)) (Lift.period a.m) (twice a.F.unit) := by
  have e := exact_prefix.mp ((exact_fit (r:=r) size).mpr match_s)
  have g : Agrees a.w (join a s k r) (max (limit a.m) (width a.w a.T)) := by
    intro j hj
    by_cases p : j < limit a.m
    · rw [get (by omega)]
      simp [bit,p]
    exact e j (by omega)
  obtain ⟨raw,law⟩ := Reachability.extend a.entry a.law (Nat.le_max_left _ _)
    (covers_iff.mpr (Nat.le_max_right _ _)) g
  exact ⟨raw,Reachability.realised raw.lift law,Lift.carried raw.lift law⟩

#print axioms criterion
#print axioms exact_fit
#print axioms primitive
#print axioms preserve
end TurmiteLean.Highways.SingleRight.Second.Atlas.Splice
