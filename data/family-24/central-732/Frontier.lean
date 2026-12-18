import ClockBound

/-! The exact prefix of a blank turn history. No bound on the number
of wraps is needed. Width uses unwrapped departure ranks. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Frontier
open Reachability FreeTurn Lift Itinerary
variable {w v : Word} {m T k : Nat}

def width (w : Word) : Nat → Nat
  | 0 => 0
  | i+1 => max (width w i) (FreeTurn.count w (orbit w i).cell i + 1)

theorem covers_iff : Covers w T k ↔ width w T ≤ k := by
  induction T with
  | zero => simp [width,Covers]
  | succ i ih =>
    rw [width,Nat.max_le,← ih]
    constructor
    · intro h
      exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
    · intro h j hj
      by_cases e : j = i
      · subst j;exact h.2
      · exact h.1 j (by omega)

/-- Every new rank is precisely the next previously unread index. -/
theorem consecutive (w : Word) (T : Nat) :
    FreeTurn.count w (orbit w T).cell T ≤ width w T := by
  have z := (covers_iff (w:=w) (T:=T)).mpr (Nat.le_refl _)
  suffices ∀ U B, Covers w U B → ∀ p, FreeTurn.count w p U ≤ B from this T _ z _
  intro U B u p
  induction U with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [FreeTurn.count]
    split
    · next e => subst p;exact u i (by omega)
    · simpa using ih (fun j l => u j (by omega))

theorem same_turn (c : Covers w T k) (e : Agrees w v k)
    (h : FreeTurn.count w (orbit w T).cell T < k) : actual w T = actual v T := by
  obtain ⟨a,_,b⟩ := same_history c e
  have q := e _ h
  unfold actual
  rw [← a,← b]
  exact q

/-- Necessity and sufficiency. A word may be shorter than the width. -/
theorem exact_prefix :
    (∀ i < T, actual w i = actual v i) ↔ Agrees w v (width w T) := by
  induction T with
  | zero => simp [width,Agrees]
  | succ i ih =>
    constructor
    · intro a
      have e := ih.mp (fun j hj => a j (by omega))
      obtain ⟨x,_,g⟩ := same_history (covers_iff.mpr (Nat.le_refl _)) e
      have y := a i (by omega)
      unfold actual at y
      rw [← x,← g] at y
      intro j hj
      rw [width] at hj
      have z := consecutive w i
      by_cases b : j < width w i
      · exact e j b
      · have d : j = FreeTurn.count w (orbit w i).cell i := by omega
        rw [d];exact y
    · intro e j hj
      have u : Covers w (i+1) (width w (i+1)) := covers_iff.mpr (Nat.le_refl _)
      exact same_turn (fun z hz => u z (by omega)) e (u j hj)

/-- A letter flip at a fresh rank changes the turn at that clock,
with identical poses and unwrapped counts up to the choice. -/
theorem fork (u : width w T = k)
    (r : FreeTurn.count w (orbit w T).cell T = k)
    (e : Agrees w v k) (diff : letter w k ≠ letter v k) :
    (∀ j < T, actual w j = actual v j) ∧ actual w T ≠ actual v T ∧
      (orbit w T).cell = (orbit v T).cell ∧ (orbit w T).heading = (orbit v T).heading ∧
      ∀ p, FreeTurn.count w p T = FreeTurn.count v p T := by
  have h := same_history (covers_iff.mpr (Nat.le_of_eq u)) e
  refine ⟨exact_prefix.mpr (u.symm ▸ e),?_,h⟩
  unfold actual
  rw [← h.1,← h.2.2,r]
  exact diff

def first (w : Word) {m : Nat} (d : Split m) (T : Nat) (F : Frame) : Prop :=
  Compatible m w ∧ RawEntry w d T F ∧ ∀ t < T, ∀ G, ¬RawEntry w d t G

/-- Histories stopped on first reaching the specified split cannot
strictly extend each other's spelling, even across different lengths. -/
theorem prefix_free {d : Split m} {F G : Frame} {U : Nat}
    (h : first w d T F) (l : first v d U G)
    (e : Agrees w v (max (limit m) (width w T))) :
    T = U ∧ width w T = width v U := by
  have c : Covers w T (max (limit m) (width w T)) := covers_iff.mpr (Nat.le_max_right _ _)
  have a : ∀ j < T, actual w j = actual v j :=
    exact_prefix.mpr (fun j hj => e j (by omega))
  have b : T ≤ U := by
    apply Nat.le_of_not_gt
    intro z
    have f : Agrees v w (max (limit m) (width v U)) := by
      have y : Agrees v w (width v U) := exact_prefix.mp (fun j hj => (a j (by omega)).symm)
      intro j hj
      by_cases x : j < limit m
      · exact (e j (by omega)).symm
      · exact y j (by omega)
    exact h.2.2 U z G (Reachability.extend l.2.1 l.1 (Nat.le_max_left _ _)
      (covers_iff.mpr (Nat.le_max_right _ _)) f).1
  have q : U ≤ T := Nat.le_of_not_gt (fun z =>
    l.2.2 T z F (Reachability.extend h.2.1 h.1 (Nat.le_max_left _ _) c e).1)
  have eq := Nat.le_antisymm b q
  subst U
  refine ⟨rfl,Nat.le_antisymm (covers_iff.mp ?_) (covers_iff.mp ?_)⟩
  · intro i hi
    have g := same_history (T:=i) (fun j hj => c j (by omega)) e
    rw [g.1,g.2.2]
    exact (covers_iff.mpr (Nat.le_refl (width v T))) i hi
  · intro i hi
    have g := same_history (T:=i) (fun j hj => c j (by omega)) e
    rw [← g.1,← g.2.2]
    exact (covers_iff.mpr (Nat.le_refl (width w T))) i hi

#print axioms exact_prefix
#print axioms fork
#print axioms prefix_free
end TurmiteLean.Highways.SingleRight.Second.Atlas.Frontier
