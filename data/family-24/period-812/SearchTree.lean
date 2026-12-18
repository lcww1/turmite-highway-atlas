import Frontier

/-! Constructive enumeration of the reachable histories through a
deadline. A node has a k-letter cyclic prefix. Only branch if the orbit
actually needs another letter. Words may be much shorter than k. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.SearchTree
open Reachability Lift Frontier FreeTurn Itinerary
variable {w v u : Word} {m k T U fuel : Nat}
set_option maxHeartbeats 6000000

def child (w : Word) (k : Nat) (h : 0 < k) (r : Rotor) :=
  Completion.make w k h 1 r

def grow (U : Nat) : Nat → Word → (k : Nat) → 0 < k → List Word
  | 0, w, _, _ => [w]
  | d+1, w, k, h =>
    if width w U ≤ k then [w] else
      grow U d (child w k h .left) (k+1) (by omega) ++
      grow U d (child w k h .right) (k+1) (by omega)

theorem atFork (w : Word) (k : Nat) (h : 0 < k) (r : Rotor) :
    letter (child w k h r) k = r := by
  rw [child,Completion.get _ _ _ _ (by omega)]
  simp

theorem ancestry {h : 0 < k} (a : v ∈ grow U fuel w k h) : Agrees w v k := by
  induction fuel generalizing w k with
  | zero => simp [grow] at a;subst v;exact fun _ _ => rfl
  | succ fuel ih =>
    rw [grow] at a
    split at a
    · simp at a;subst v;exact fun _ _ => rfl
    rw [List.mem_append] at a
    rcases a with a|a
    · exact fun i hi => (Completion.keeps w h 1 .left i hi).trans (ih a i (by omega))
    · exact fun i hi => (Completion.keeps w h 1 .right i hi).trans (ih a i (by omega))

theorem agreement (a : Agrees w v k) (b : width w U ≤ k) :
    width v U ≤ k := by
  have e := covers_iff.mpr b
  apply covers_iff.mp
  intro i hi
  have g := same_history (T:=i) (fun j hj => e j (by omega)) a
  rw [← g.1,← g.2.2]
  exact e i hi

theorem cover (h : 0 < k) (a : Agrees w v k) (b : width v U ≤ k+fuel) :
    ∃ z ∈ grow U fuel w k h, Agrees v z k ∧ Agrees v z (width v U) := by
  induction fuel generalizing w k with
  | zero =>
    exact ⟨w,by simp [grow],fun i hi => (a i hi).symm,fun i hi => (a i (by omega)).symm⟩
  | succ fuel ih =>
    rw [grow]
    split
    · next small =>
      have c := agreement a small
      exact ⟨w,by simp,fun i hi => (a i hi).symm,fun i hi => (a i (by omega)).symm⟩
    have z : Agrees (child w k h (letter v k)) v (k+1) := by
      intro j hj
      by_cases e : j = k
      · subst j;exact atFork _ _ _ _
      exact (Completion.keeps w h 1 (letter v k) j (by omega)).symm.trans (a j (by omega))
    obtain ⟨u,mem,r,s⟩ := ih (by omega) z (by omega)
    refine ⟨u,?_,fun i hi => r i (by omega),s⟩
    rw [List.mem_append]
    cases e : letter v k <;> rw [e] at mem
    · exact .inl mem
    · exact .inr mem

private theorem separate {h : 0 < k} (cross : k < width w U)
    (a : v ∈ grow U fuel (child w k h .left) (k+1) (by omega))
    (b : u ∈ grow U fuel (child w k h .right) (k+1) (by omega)) :
    ¬(∀ i < U, actual v i = actual u i) := by
  intro eq
  have f := ancestry a
  have g := ancestry b
  have x : k < width v U := by
    apply Nat.lt_of_not_ge
    intro le
    have y : Agrees v w k :=
      fun i hi => (f i (by omega)).symm.trans (Completion.keeps w h 1 .left i hi).symm
    have z := agreement y le
    omega
  have q := (atFork w k h .left).symm.trans ((f k (by omega)).trans
    ((exact_prefix.mp eq k x).trans ((g k (by omega)).symm.trans (atFork w k h .right))))
  cases q

/-- The tree has no repeated turn histories. -/
theorem distinct (U fuel : Nat) (w : Word) (k : Nat) (h : 0 < k) :
    (grow U fuel w k h).Pairwise (fun v u => ¬(∀ i < U, actual v i = actual u i)) := by
  induction fuel generalizing w k with
  | zero => simp [grow]
  | succ fuel ih =>
    rw [grow]
    split
    · simp
    · next q =>
      rw [List.pairwise_append]
      exact ⟨ih _ _ _,ih _ _ _,fun _ v _ u => separate (Nat.lt_of_not_ge q) v u⟩

def candidates (m U : Nat) :=
  grow U ((U-ClockBound.clock m+3)/4) (word m) (limit m) (by unfold limit;omega)

theorem all_compatible (a : w ∈ candidates m U) : Compatible m w := by
  have g := ancestry a
  intro i hi
  have z := g i hi
  rw [letter,word_length] at z
  exact z.symm

theorem exhaustive (h : 3 ≤ m) (a : Compatible m v) :
    ∃ z ∈ candidates m U, Agrees v z (limit m) ∧ Agrees v z (width v U) := by
  have b : Agrees (word m) v (limit m) := by
    intro i hi
    rw [letter,word_length];exact (a i hi).symm
  exact cover (by unfold limit;omega) b
    (covers_iff.mp (ClockBound.covered h a (Nat.le_refl U)))

/-- Exactly the same stage, clock and frame are reached by a member
of the finite tree. The witness in the tree can be a proper power. -/
theorem by_deadline (d : Second.Split m) (F : Frame) (t : T ≤ U) :
    (∃ v : Word, Compatible m v ∧ RawEntry v d T F) ↔
      ∃ z ∈ candidates m U, RawEntry z d T F := by
  constructor
  · rintro ⟨v,c,e⟩
    obtain ⟨z,mem,head,tail⟩ := exhaustive (U:=U) (by have := d.aa;omega) c
    have b : Agrees v z (max (limit m) (width v U)) := by
      intro j hj
      by_cases q : j < limit m
      · exact head j q
      exact tail j (by omega)
    have u : Covers v T (max (limit m) (width v U)) :=
      fun i hi => (covers_iff.mpr (Nat.le_max_right _ (width v U))) i (by omega)
    exact ⟨z,mem,(Reachability.extend e c (Nat.le_max_left _ _) u b).1⟩
  · rintro ⟨z,mem,e⟩
    exact ⟨z,all_compatible mem,e⟩

#print axioms distinct
#print axioms exhaustive
#print axioms by_deadline
end TurmiteLean.Highways.SingleRight.Second.Atlas.SearchTree
