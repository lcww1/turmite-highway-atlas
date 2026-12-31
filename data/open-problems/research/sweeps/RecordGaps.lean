import Applications

/-! Records for literal L/R walks. No finite trace is assumed or certified here.
Uses the registered velocity study and its original definitions. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory Filter Topology

variable {w : Word} {s : State}

/-- Arbitrarily late intervals of any requested length with no new radius record. -/
def LongPlateaux (w : Word) (s : State) : Prop :=
  ∀ L T : ℕ, ∃ t ≥ T, radius w s (t + L) = radius w s t

theorem record_mono (w : Word) (s : State) : Monotone (radius w s) := by
  intro a b h
  exact Finset.sup_le fun i hi =>
    at_most w s (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h)

theorem plateau_excludes (gap : LongPlateaux w s) : ¬ Highway w s := by
  rintro ⟨A,p,v,hp,hv,tr⟩
  obtain ⟨C,x,y⟩ := components hp tr
  have err (t : ℕ) :
      p * radius w s t ≤ t * size v + C ∧ t * size v ≤ p * radius w s t + C := by
    simpa only [Int.natAbs_natCast] using coordinate_error (radius_error x y) t
  have hd : 1 ≤ size v := by
    unfold size
    by_contra h
    exact hv (Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega))
  obtain ⟨t,_,eq⟩ := gap (2*C+1) 0
  have a := (err t).1
  have b := (err (t+(2*C+1))).2
  rw [eq, Nat.add_mul t] at b
  have c := Nat.mul_le_mul_left (2*C+1) hd
  rw [Nat.mul_one] at c
  omega

/-- The converse uses the multiscale bound in the velocity proof. -/
theorem plateaux_iff (valid : Valid w s) (paint : Painted s) :
    LongPlateaux w s ↔ ¬ Highway w s := by
  refine ⟨plateau_excludes, fun no L T => ?_⟩
  let B := T + L + 1
  have hb : 0 < B := by unfold B; omega
  have neg : ¬ ∃ e, Tail w s e := fun h => no ((highway_iff_tail valid paint).mpr h)
  obtain ⟨C,slow⟩ := slow_radius valid paint neg (2*B) (by omega)
  have mono := record_mono w s
  by_contra bad
  have grows (u : ℕ) : radius w s u < radius w s (u+B) := by
    by_contra h
    apply bad
    refine ⟨u+T,by omega,?_⟩
    have a := mono (show u ≤ u+T by omega)
    have b := mono (show u+T ≤ u+T+L by omega)
    have c := mono (show u+T+L ≤ u+B by unfold B; omega)
    omega
  have lower (n : ℕ) : n ≤ radius w s (n*B) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.succ_mul]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows _))
  have lo := lower ((C+1)*2)
  rw [Nat.mul_assoc] at lo
  have hi := slow ((C+1)*2*B)
  rw [Nat.mul_assoc, Nat.mul_div_cancel _ (show 0 < 2*B by omega)] at hi
  omega

theorem plateaux_iff_zero (valid : Valid w s) (paint : Painted s) :
    LongPlateaux w s ↔ Tendsto (average w s) atTop (𝓝 (0,0)) :=
  (plateaux_iff valid paint).trans (zero_iff valid paint).symm

theorem plateaux_iff_memory (both : Mixed w) (valid : Valid w s) (paint : Painted s) :
    LongPlateaux w s ↔ ¬ BoundedMemory w s :=
  (plateaux_iff_zero valid paint).trans (memory_iff_zero both valid paint).symm

/-- A new high and a new low on one axis restrict every proposed translation.
The two times may be supplied in either order. -/
theorem opposite_records {A p a b : ℕ} {v : Cell} (e : Side)
    (hp : 0 < p) (tr : Translates w s A p v)
    (high : ∀ i < a, coord e (pos w s i) < coord e (pos w s a))
    (low : ∀ i < b, coord e (pos w s b) < coord e (pos w s i)) :
    min a b < A+p := by
  by_contra h
  have qa := tr (a-p) (by omega)
  have qb := tr (b-p) (by omega)
  rw [Nat.sub_add_cancel (by omega : p ≤ a)] at qa
  rw [Nat.sub_add_cancel (by omega : p ≤ b)] at qb
  have hi := high (a-p) (by omega)
  have lo := low (b-p) (by omega)
  rw [qa,coord_shift] at hi
  rw [qb,coord_shift] at lo
  omega

#print axioms plateaux_iff
#print axioms plateaux_iff_zero
#print axioms plateaux_iff_memory
#print axioms opposite_records
end TurmiteLean.Highways.Velocity
