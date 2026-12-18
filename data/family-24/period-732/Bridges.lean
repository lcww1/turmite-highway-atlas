import Conservation

/-! Each bridge ends at its prescribed inlet. No step on the bridge
reads a protected cell. Coordinates use the fixed local frame. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Bridges
open Lift Peel

def route (p : Pose) : List Rotor → Pose → Bool
  | [], q => decide (p = q)
  | r :: rs, q => decide (¬zone p.1) && route (Peel.forward p r) rs q

def exits : List Pose := [((-6,0),.west), ((-5,-3),.west), ((-5,-1),.west), ((-4,-4),.west), ((-3,-5),.west), ((-1,-6),.south), ((0,-5),.south), ((1,-4),.south)]
def inlets : List Pose := [((-5,0),.north), ((-4,-3),.north), ((-4,-2),.east), ((-3,-4),.north), ((-2,-5),.north), ((-1,-5),.west), ((0,-4),.west), ((2,-3),.north)]

def roads : List (Pose × Pose × List Rotor) := [
  (((-6,0),.west), ((-5,0),.north), [.left, .left, .left]),
  (((-6,0),.west), ((-4,-3),.north), [.left, .left, .right, .right, .left, .left, .right, .left, .left]),
  (((-6,0),.west), ((-4,-2),.east), [.left, .left, .right, .left]),
  (((-6,0),.west), ((-3,-4),.north), [.left, .left, .right, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-6,0),.west), ((-2,-5),.north), [.left, .left, .right, .right, .left, .left, .right, .left, .right, .left, .right, .left, .left]),
  (((-6,0),.west), ((-1,-5),.west), [.left, .left, .right, .right, .left, .left, .right, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .left]),
  (((-6,0),.west), ((0,-4),.west), [.left, .left, .right, .right, .left, .left, .right, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-6,0),.west), ((2,-3),.north), [.left, .left, .right, .right, .left, .left, .right, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .right, .left]),
  (((-5,-3),.west), ((-5,0),.north), [.right, .left, .right, .right, .left]),
  (((-5,-3),.west), ((-4,-3),.north), [.left, .left, .left]),
  (((-5,-3),.west), ((-4,-2),.east), [.right, .right]),
  (((-5,-3),.west), ((-3,-4),.north), [.left, .left, .right, .left, .left]),
  (((-5,-3),.west), ((-2,-5),.north), [.left, .left, .right, .left, .right, .left, .left]),
  (((-5,-3),.west), ((-1,-5),.west), [.left, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .left]),
  (((-5,-3),.west), ((0,-4),.west), [.left, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-5,-3),.west), ((2,-3),.north), [.left, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .right, .left]),
  (((-5,-1),.west), ((-5,0),.north), [.right]),
  (((-5,-1),.west), ((-4,-3),.north), [.left, .right, .left, .left, .right, .left, .left]),
  (((-5,-1),.west), ((-4,-2),.east), [.left, .left]),
  (((-5,-1),.west), ((-3,-4),.north), [.left, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-5,-1),.west), ((-2,-5),.north), [.left, .right, .left, .left, .right, .left, .right, .left, .right, .left, .left]),
  (((-5,-1),.west), ((-1,-5),.west), [.left, .right, .left, .left, .right, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .left]),
  (((-5,-1),.west), ((0,-4),.west), [.left, .right, .left, .left, .right, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-5,-1),.west), ((2,-3),.north), [.left, .right, .left, .left, .right, .left, .right, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .right, .left]),
  (((-4,-4),.west), ((-5,0),.north), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right, .left]),
  (((-4,-4),.west), ((-4,-3),.north), [.right]),
  (((-4,-4),.west), ((-4,-2),.east), [.left, .right, .right, .left, .right, .right, .left, .right]),
  (((-4,-4),.west), ((-3,-4),.north), [.left, .left, .left]),
  (((-4,-4),.west), ((-2,-5),.north), [.left, .left, .right, .left, .left]),
  (((-4,-4),.west), ((-1,-5),.west), [.left, .left, .right, .left, .right, .left, .left, .right, .left, .left]),
  (((-4,-4),.west), ((0,-4),.west), [.left, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-4,-4),.west), ((2,-3),.north), [.left, .left, .right, .left, .right, .left, .left, .right, .left, .right, .left, .right, .left]),
  (((-3,-5),.west), ((-5,0),.north), [.left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left]),
  (((-3,-5),.west), ((-4,-3),.north), [.left, .right, .right, .left, .right, .right, .left]),
  (((-3,-5),.west), ((-4,-2),.east), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right]),
  (((-3,-5),.west), ((-3,-4),.north), [.right]),
  (((-3,-5),.west), ((-2,-5),.north), [.left, .left, .left]),
  (((-3,-5),.west), ((-1,-5),.west), [.left, .left, .right, .left, .left, .right, .left, .left]),
  (((-3,-5),.west), ((0,-4),.west), [.left, .left, .right, .left, .left, .right, .left, .right, .left, .left]),
  (((-3,-5),.west), ((2,-3),.north), [.left, .left, .right, .left, .left, .right, .left, .right, .left, .right, .left]),
  (((-1,-6),.south), ((-5,0),.north), [.right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left]),
  (((-1,-6),.south), ((-4,-3),.north), [.right, .left, .right, .right, .left, .right, .left, .right, .right, .left]),
  (((-1,-6),.south), ((-4,-2),.east), [.right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right]),
  (((-1,-6),.south), ((-3,-4),.north), [.right, .left, .right, .right, .left, .right, .right, .left]),
  (((-1,-6),.south), ((-2,-5),.north), [.right, .right]),
  (((-1,-6),.south), ((-1,-5),.west), [.left, .left, .left]),
  (((-1,-6),.south), ((0,-4),.west), [.left, .left, .right, .left, .left]),
  (((-1,-6),.south), ((2,-3),.north), [.left, .left, .right, .left, .right, .left]),
  (((0,-5),.south), ((-5,0),.north), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left]),
  (((0,-5),.south), ((-4,-3),.north), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left]),
  (((0,-5),.south), ((-4,-2),.east), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right]),
  (((0,-5),.south), ((-3,-4),.north), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .right, .left]),
  (((0,-5),.south), ((-2,-5),.north), [.left, .right, .right, .left, .right, .right, .left, .right]),
  (((0,-5),.south), ((-1,-5),.west), [.right]),
  (((0,-5),.south), ((0,-4),.west), [.left, .left, .left]),
  (((0,-5),.south), ((2,-3),.north), [.left, .left, .right, .left]),
  (((1,-4),.south), ((-5,0),.north), [.left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left]),
  (((1,-4),.south), ((-4,-3),.north), [.left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left]),
  (((1,-4),.south), ((-4,-2),.east), [.left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right]),
  (((1,-4),.south), ((-3,-4),.north), [.left, .right, .right, .left, .right, .left, .right, .left, .right, .right, .left, .right, .left, .right, .right, .left]),
  (((1,-4),.south), ((-2,-5),.north), [.left, .right, .right, .left, .right, .left, .right, .right, .left, .right]),
  (((1,-4),.south), ((-1,-5),.west), [.left, .right, .right, .left, .right, .right, .left]),
  (((1,-4),.south), ((0,-4),.west), [.right]),
  (((1,-4),.south), ((2,-3),.north), [.left, .left])]

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def link (p q : Pose) : List Rotor :=
  ((roads.find? fun t => decide (t.1 = p ∧ t.2.1 = q)).map (·.2.2)).getD []

theorem checked : ∀ p ∈ exits, ∀ q ∈ inlets,
    (link p q).length ≤ 24 ∧ route p (link p q) q = true := by
  decide +kernel

#print axioms checked
end TurmiteLean.Highways.SingleRight.Second.Atlas.Bridges
