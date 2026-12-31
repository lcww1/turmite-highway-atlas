import Std

/- Arithmetic filter for reference 11. The inputs are counts at the cutoff
before the short approach. See README for the geometric assumptions.
This file does not assert that an arbitrary orbit satisfies the assumptions. -/
namespace OP07

/-- Number of right turns in the first k departures, used only for k ≤ 63. -/
def due (k : Nat) : Nat :=
  if k < 10 then 0 else if k < 21 then 1 else if k < 32 then 2
  else if k < 43 then 3 else if k < 54 then 4 else 5

set_option maxHeartbeats 2000000

theorem kBound (n g k re rw : Nat)
    (excess : (n = 12 ∧ (g = 10 ∨ g = 12)) ∨ (n = 14 ∧ g = 12))
    (flow : n + 10 + rw = g + 9 + re)
    (forced : k ≤ 63 → re + rw = due k)
    (last : k = 10 ∨ k = 21 ∨ k = 32 ∨ k = 43 ∨ k = 54 → 1 ≤ rw) :
    ((n = 12 ∧ g = 12) ∧ ((11 ≤ k ∧ k ≤ 20) ∨ (32 ≤ k ∧ k ≤ 42) ∨ 54 ≤ k)) ∨
    ((n = 12 ∧ g = 10 ∨ n = 14 ∧ g = 12) ∧ ((33 ≤ k ∧ k ≤ 42) ∨ 54 ≤ k)) := by
  by_cases h : k ≤ 53
  · specialize forced (by omega)
    unfold due at forced
    split at forced <;> (repeat' split at forced) <;> omega
  · omega

theorem jBound (n x j je jw f us un : Nat)
    (extra : n = 12 ∨ n = 14) (east : x ≤ 10) (load : j ≤ 31)
    (north : n + je = x + jw) (jturn : je + jw = due j)
    (fcount : f = 8 ∨ f = 10 ∨ f = 12)
    (uflow : x + us = 10 + un) (uturn : us + un = due (f + x)) :
    n = 12 ∧ x = 10 ∧ 21 ≤ j ∧ je = 0 ∧ jw = 2 ∧ f = 12 ∧ us = 1 ∧ un = 1 := by
  have q : n = 12 ∧ x = 10 ∧ 21 ≤ j ∧ je = 0 ∧ jw = 2 := by
    unfold due at jturn
    split at jturn <;> (repeat' split at jturn) <;> omega
  unfold due at uturn
  split at uturn <;> (repeat' split at uturn) <;> omega

#print axioms kBound
#print axioms jBound
end OP07
