import Load

/-! The inlet and exit pair multiset is independent of the split. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def bill (w : Leg → Nat) : List Leg → Nat
  | [] => 0
  | l :: t => w l + bill w t

theorem combine (w : Leg → Nat) (a b : List Leg) :
    bill w (a++b) = bill w a + bill w b := by
  induction a with
  | nil => simp [bill]
  | cons _ _ ih => simp [bill,ih,Nat.add_assoc]

theorem multiply (w : Leg → Nat) (x : Leg) (i : Nat) :
    bill w (List.replicate i x) = i * w x := by
  induction i with
  | zero => simp [bill]
  | succ i ih => rw [more,combine,ih]; simp [bill,Nat.succ_mul]

theorem size (d : Split m) (hc : d.c < m) :
    (plan d).length = 12*(m+2)-11 := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp only [plan,List.length_append]
  simp only [plan, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem duration (d : Split m) (hc : d.c < m) :
    bill Leg.ticks (plan d) = 74*(m+2)-80-4*(d.a+d.b+d.c) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp only [plan,combine]
  simp only [plan, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34,multiply]
  simp only [bill]
  omega

def inventory (m : Nat) (w : Pose → Pose → Nat) : Nat :=
  (2*m)*w ((-2,-5),.north) ((-3,-5),.west) +
  (2*m)*w ((-4,-3),.north) ((-5,-3),.west) +
  (1)*w ((-2,-5),.north) ((-1,-6),.south) +
  (m)*w ((-1,-5),.west) ((-1,-6),.south) +
  (3*m+2)*w ((-3,-4),.north) ((-4,-4),.west) +
  (1)*w ((-4,-3),.north) ((-4,-4),.west) +
  (1)*w ((-2,-5),.north) ((0,-5),.south) +
  (m)*w ((0,-4),.west) ((0,-5),.south) +
  (1)*w ((-1,-5),.west) ((-4,-4),.west) +
  (1)*w ((-4,-3),.north) ((-5,-1),.west) +
  (m)*w ((-5,0),.north) ((-6,0),.west) +
  (m+1)*w ((-4,-2),.east) ((-5,-1),.west) +
  (2)*w ((-3,-4),.north) ((1,-4),.south) +
  (m-1)*w ((2,-3),.north) ((1,-4),.south) +
  (1)*w ((0,-4),.west) ((-5,-1),.west) +
  (1)*w ((-5,0),.north) ((-5,-1),.west) +
  (1)*w ((-4,-2),.east) ((-5,-3),.west) +
  (1)*w ((-3,-4),.north) ((-3,-5),.west)

theorem flux (d : Split m) (hc : d.c < m) (w : Pose → Pose → Nat) :
    bill (fun t => w t.inlet t.outlet) (plan d) = inventory m w := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  have h0 : 2*m = (m)+(1)+(d.b+1)+(m-2-d.b) := by omega
  have h1 : 2*m = (m)+(1)+(d.a+2)+(m-3-d.a) := by omega
  have h3 : m = (d.c)+(m-d.c) := by omega
  have h4 : 3*m+2 = (m)+(2)+(m-1)+(2)+(m-1) := by omega
  have h7 : m = (m-d.c)+(d.c) := by omega
  have h10 : m = (m-1)+(1) := by omega
  have h11 : m+1 = (m-1)+(2) := by omega
  have h12 : 2 = (1)+(1) := by omega
  have h13 : m-1 = (d.c)+(m-1-d.c) := by omega
  simp only [plan,combine]
  simp only [plan, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34,multiply]
  simp only [bill,Nat.add_zero]
  unfold inventory
  have t0 : (2*m)*w ((-2,-5),.north) ((-3,-5),.west) = (m)*w ((-2,-5),.north) ((-3,-5),.west) + (1)*w ((-2,-5),.north) ((-3,-5),.west) + (d.b+1)*w ((-2,-5),.north) ((-3,-5),.west) + (m-2-d.b)*w ((-2,-5),.north) ((-3,-5),.west) := by
    exact (congrArg (· * w ((-2,-5),.north) ((-3,-5),.west)) h0).trans (by simp only [Nat.add_mul])
  rw [t0]
  have t1 : (2*m)*w ((-4,-3),.north) ((-5,-3),.west) = (m)*w ((-4,-3),.north) ((-5,-3),.west) + (1)*w ((-4,-3),.north) ((-5,-3),.west) + (d.a+2)*w ((-4,-3),.north) ((-5,-3),.west) + (m-3-d.a)*w ((-4,-3),.north) ((-5,-3),.west) := by
    exact (congrArg (· * w ((-4,-3),.north) ((-5,-3),.west)) h1).trans (by simp only [Nat.add_mul])
  rw [t1]
  have t3 : (m)*w ((-1,-5),.west) ((-1,-6),.south) = (d.c)*w ((-1,-5),.west) ((-1,-6),.south) + (m-d.c)*w ((-1,-5),.west) ((-1,-6),.south) := by
    exact (congrArg (· * w ((-1,-5),.west) ((-1,-6),.south)) h3).trans (by simp only [Nat.add_mul])
  rw [t3]
  have t4 : (3*m+2)*w ((-3,-4),.north) ((-4,-4),.west) = (m)*w ((-3,-4),.north) ((-4,-4),.west) + (2)*w ((-3,-4),.north) ((-4,-4),.west) + (m-1)*w ((-3,-4),.north) ((-4,-4),.west) + (2)*w ((-3,-4),.north) ((-4,-4),.west) + (m-1)*w ((-3,-4),.north) ((-4,-4),.west) := by
    exact (congrArg (· * w ((-3,-4),.north) ((-4,-4),.west)) h4).trans (by simp only [Nat.add_mul])
  rw [t4]
  have t7 : (m)*w ((0,-4),.west) ((0,-5),.south) = (m-d.c)*w ((0,-4),.west) ((0,-5),.south) + (d.c)*w ((0,-4),.west) ((0,-5),.south) := by
    exact (congrArg (· * w ((0,-4),.west) ((0,-5),.south)) h7).trans (by simp only [Nat.add_mul])
  rw [t7]
  have t10 : (m)*w ((-5,0),.north) ((-6,0),.west) = (m-1)*w ((-5,0),.north) ((-6,0),.west) + (1)*w ((-5,0),.north) ((-6,0),.west) := by
    exact (congrArg (· * w ((-5,0),.north) ((-6,0),.west)) h10).trans (by simp only [Nat.add_mul])
  rw [t10]
  have t11 : (m+1)*w ((-4,-2),.east) ((-5,-1),.west) = (m-1)*w ((-4,-2),.east) ((-5,-1),.west) + (2)*w ((-4,-2),.east) ((-5,-1),.west) := by
    exact (congrArg (· * w ((-4,-2),.east) ((-5,-1),.west)) h11).trans (by simp only [Nat.add_mul])
  rw [t11]
  have t12 : (2)*w ((-3,-4),.north) ((1,-4),.south) = (1)*w ((-3,-4),.north) ((1,-4),.south) + (1)*w ((-3,-4),.north) ((1,-4),.south) := by
    exact (congrArg (· * w ((-3,-4),.north) ((1,-4),.south)) h12).trans (by simp only [Nat.add_mul])
  rw [t12]
  have t13 : (m-1)*w ((2,-3),.north) ((1,-4),.south) = (d.c)*w ((2,-3),.north) ((1,-4),.south) + (m-1-d.c)*w ((2,-3),.north) ((1,-4),.south) := by
    exact (congrArg (· * w ((2,-3),.north) ((1,-4),.south)) h13).trans (by simp only [Nat.add_mul])
  rw [t13]
  simp only [Nat.one_mul]
  ac_rfl

#print axioms flux
#print axioms size
#print axioms duration
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
