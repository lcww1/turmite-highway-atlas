import RecordGaps

/-! Bounded gains in long windows. Applications to successive edge and face records.
The numerical data and the hypotheses about infinitely many passages are external. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory Filter Topology

variable {w : Word} {s : State}

/-- Even C increases are harmless if the window can be made arbitrarily long. -/
theorem bounded_gain (C : ℕ)
    (windows : ∀ L T : ℕ, ∃ t ≥ T, radius w s (t + L) ≤ radius w s t + C) :
    LongPlateaux w s := by
  intro L T
  obtain ⟨a,ha,h⟩ := windows ((C+1)*L) T
  by_contra bad
  have grows (b : ℕ) (hb : T ≤ b) : radius w s b < radius w s (b+L) := by
    have m := record_mono w s (show b ≤ b+L by omega)
    by_contra hn
    exact bad ⟨b,hb,by omega⟩
  have lower (n : ℕ) : radius w s a + n ≤ radius w s (a+n*L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc a (n*L) L]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows (a+n*L) (by omega)))
  have := lower (C+1)
  omega

/-- An auxiliary height need only track the head norm up to a fixed error.
In particular one may use the face norm with error one. -/
theorem height_windows (D : ℕ → ℕ) (e : ℕ)
    (above : ∀ t, D t ≤ size (offset w s t) + e)
    (below : ∀ t, size (offset w s t) ≤ D t + e)
    (windows : ∀ L T : ℕ, ∃ a ≥ T, ∀ u, a ≤ u → u ≤ a+L → D u ≤ D a) :
    LongPlateaux w s := by
  apply bounded_gain (2*e)
  intro L T
  obtain ⟨a,ha,limit⟩ := windows L T
  refine ⟨a,ha, Finset.sup_le fun u hu => ?_⟩
  have le : u ≤ a+L := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  by_cases early : u ≤ a
  · have := at_most w s early
    omega
  · have := limit u (by omega) le
    have := at_most w s (le_refl a)
    have := above a
    have := below u
    omega

/-- Arbitrarily long passage intervals whose preterminal positions remain
inside the existing radius. No global circuit schedule is required. -/
theorem box_passages
    (gaps : ∀ L T : ℕ, ∃ a ≥ T, ∃ b > a+L,
      ∀ u, a ≤ u → u < b → size (offset w s u) ≤ radius w s a) :
    LongPlateaux w s := by
  apply bounded_gain 0
  intro L T
  obtain ⟨a,ha,b,hb,inside⟩ := gaps L T
  refine ⟨a,ha,Finset.sup_le fun u hu => ?_⟩
  have le : u ≤ a+L := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  by_cases early : u ≤ a
  · exact at_most w s early
  · exact inside u (by omega) (by omega)

/-- A nonzero last read at a fresh position within the passage suffices,
even if intervening box records occur. -/
theorem stale_passages (both : Mixed w) (valid : Valid w s) (paint : Painted s)
    (gaps : ∀ D N : ℕ, ∃ a ≥ N, ∃ b ≥ a+D, old w s b ≠ 0 ∧
      ∀ j, a ≤ j → j < b → pos w s j ≠ pos w s b) :
    LongPlateaux w s := by
  apply (plateaux_iff_memory both valid paint).mpr
  rintro ⟨D,N,short⟩
  obtain ⟨a,ha,b,hb,read,absent⟩ := gaps D N
  exact short b (by omega) ⟨read,fun j before late => absent j (by omega) before⟩

#print axioms bounded_gain
#print axioms height_windows
#print axioms box_passages
#print axioms stale_passages
end TurmiteLean.Highways.Velocity
