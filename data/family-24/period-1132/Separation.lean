import Shield
import Rival788
import Rival844
import Rival900

/-! The drift in either coordinate over 80n−68 steps would have magnitude
strictly between two and three. This excludes even an eventual path period. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Twenty.Separation
open _root_.TurmiteLean.Highways.SingleRight.Second.Atlas

theorem between (p q z : Int) (pos : 0 < p) (lo : p*2 < q) (hi : q < p*3) :
    p*z ≠ q := by
  intro eq
  by_cases h : z ≤ 2
  · have e := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)
    omega
  · have e := Int.mul_le_mul_of_nonneg_left (show 3 ≤ z by omega) (Int.le_of_lt pos)
    omega

variable {v : Word} {T n : Nat} {D : Cell}

theorem exclude {p : Nat} (a : Highway (fun i => orbit v (T+i)) p D)
    (bound : (p:Int)*2 < ((80*n-68:Nat):Int)*(Int.natAbs D.1 : Int) ∧
      ((80*n-68:Nat):Int)*(Int.natAbs D.1 : Int) < (p:Int)*3)
    (t : Nat) (u : Cell) : ¬ PathFrom (orbit v) t (80*n-68) u := by
  apply Shield.excludes a _ t u
  intro z eq
  have h := a.positive
  have e := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at e
  apply between p _ (Int.natAbs z) (by omega) bound.1 bound.2
  have z := congrArg (fun k : Nat => (k : Int)) e
  simpa only [Int.natCast_mul] using z

theorem ordinary (hn : 6 ≤ n) (a : Highway (fun i => orbit v (T+i)) (56*n-52) D)
    (dir : D.1 = 2 ∨ D.1 = -2)
    (t : Nat) (u : Cell) : ¬ PathFrom (orbit v) t (80*n-68) u := by
  apply exclude a _ t u
  have eq : (Int.natAbs D.1 : Int) = 2 := by rcases dir with e|e <;> rw [e] <;> rfl
  rw [eq]
  omega

theorem balanced (hn : 6 ≤ n) (a : Highway (fun i => orbit v (T+i)) (28*n-26) D)
    (dir : D.1 = 1 ∨ D.1 = -1)
    (t : Nat) (u : Cell) : ¬ PathFrom (orbit v) t (80*n-68) u := by
  apply exclude a _ t u
  have eq : (Int.natAbs D.1 : Int) = 1 := by rcases dir with e|e <;> rw [e] <;> rfl
  rw [eq]
  omega

theorem from_gate {m : Nat} {d : Split m} {F : Frame}
    (a : Lifted.Entry v T F d) (c : Lifted.Compatible m v)
    (t : Nat) (u : Cell) : ¬ PathFrom (orbit v) t (80*(m+2)-68) u := by
  have hn : 6 ≤ m+2 := by have := d.cc; omega
  by_cases eq : d = d.flip
  · apply balanced hn (Lifted.half_carried eq a c) _ t u
    cases F with | mk b h => cases h <;> simp [Frame.unit]
  · apply ordinary hn (Lifted.carried eq a c) _ t u
    cases F with | mk b h => cases h <;> simp [Frame.unit,twice,shift]

theorem no1132 (e : Reachability.Agrees Rival788.rule v 259) (t : Nat) (u : Cell) :
    ¬ PathFrom (orbit v) t 1132 u :=
  ordinary (n:=15) (by decide) (Rival788.all v e) (by decide) t u
theorem no1212 (e : Reachability.Agrees Rival844.rule v 293) (t : Nat) (u : Cell) :
    ¬ PathFrom (orbit v) t 1212 u :=
  ordinary (n:=16) (by decide) (Rival844.all v e) (by decide) t u
theorem no1292 (e : Reachability.Agrees Rival900.rule v 329) (t : Nat) (u : Cell) :
    ¬ PathFrom (orbit v) t 1292 u :=
  ordinary (n:=17) (by decide) (Rival900.all v e) (by decide) t u

#print axioms from_gate
#print axioms no1132
#print axioms no1212
#print axioms no1292
end TurmiteLean.Highways.SingleRight.Twenty.Separation
