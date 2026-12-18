import Ports00
import Ports01
import Ports10
import Ports11

/-! The target and both choices are quantified independently. Counts
stop before the final arrival at H. No rule for the returns is assumed. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary

def entriesF (z : Leg) := if z.inlet = ((-1,-5),.west) then 1 else 0
def entriesG (z : Leg) := if z.inlet = ((0,-4),.west) then 1 else 0

theorem independent {m : Nat} (d : Split m) (hc : d.c < m) (f g : Bool) :
    ∃ trips, Build m (fun _ => 0) trips (b111 d) ∧ Good trips ∧
      bill entriesF trips = m+1+2*f.toNat ∧ bill entriesG trips = m+1+2*g.toNat ∧
      trips.length = 12*(m+2)-11+2*f.toNat+2*g.toNat := by
  have ha := d.aa
  cases f <;> cases g
  · exact ⟨_, Ports00.prepare d hc⟩
  · obtain ⟨a,b,c,e,t⟩ := Ports01.prepare d hc
    exact ⟨_,a,b,c,e,by simp [Bool.toNat];omega⟩
  · obtain ⟨a,b,c,e,t⟩ := Ports10.prepare d hc
    exact ⟨_,a,b,c,e,by simp [Bool.toNat];omega⟩
  · obtain ⟨a,b,c,e,t⟩ := Ports11.prepare d hc
    exact ⟨_,a,b,c,e,by simp [Bool.toNat];omega⟩

#print axioms independent
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
