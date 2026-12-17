import Match

/-! A sufficient exterior itinerary. At each call the walker arrives from
outside at the required inlet. No protected departures are allowed in the
gaps. The hypothesis makes no assumption on the output of any interior move. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

variable {w : Word} {F : Frame} {i t : Nat} {l : List Leg}

def Gap (w : Word) (F : Frame) (i j : Nat) :=
  i ≤ j ∧ ∀ t, i ≤ t → t < j → ∀ x, zone x → F.place x ≠ (orbit w t).cell

def AtPort (w : Word) (F : Frame) (t : Nat) (p : Pose) :=
  (orbit w t).cell = F.place p.1 ∧ (orbit w t).heading = F.dir p.2

def Calls (w : Word) (F : Frame) : List Leg → Nat → Nat → Prop
  | [], i, j => i = j
  | z::zs, i, j => ∃ t, Gap w F i t ∧ AtPort w F t z.inlet ∧ Calls w F zs (t+z.ticks) j

theorem cut (a b : List Leg) (c : Calls w F (a++b) i t) :
    ∃ j, Calls w F a i j ∧ Calls w F b j t := by
  induction a generalizing i with
  | nil => exact ⟨i,rfl,c⟩
  | cons x xs ih =>
    obtain ⟨z,g,p,h⟩ := c
    obtain ⟨k,u,v⟩ := ih h
    exact ⟨k,⟨z,g,p,u⟩,v⟩

def Counts (w : Word) (F : Frame) (i : Nat) (f : Tape) :=
  ∀ x, zone x → FreeTurn.count w (F.place x) i = f x

theorem stay (s : Gap w F i t) (c : Counts w F i f) : Counts w F t f := by
  induction t with
  | zero => rw [show i=0 from Nat.eq_zero_of_le_zero s.1] at c; exact c
  | succ t ih =>
    by_cases b : i = t+1
    · rw [← b];exact c
    have it : i ≤ t := by have := s.1; omega
    intro x hx
    rw [FreeTurn.count,ite_eq_right (s.2 _ it (by omega) x hx),Nat.add_zero]
    exact ih ⟨it,fun j a b => s.2 _ a (by omega)⟩ x hx

theorem execute (h : Build m f l g) (c : Compatible m w)
    (u : Counts w F i f) (v : Calls w F l i t) : Counts w F t g := by
  induction h generalizing i t with
  | nil => change i=t at v; rwa [← v]
  | once _ _ r =>
    obtain ⟨j,a,p,e⟩ := v
    have here := (r.valid w F t c).1.mpr ⟨j, Eq.symm e, p.1, p.2, stay a u⟩
    exact here.visits
  | join _ _ left right =>
    obtain ⟨j,a,b⟩ := cut _ _ v
    exact right (left u a) b

def Supplied (w : Word) (F : Frame) (d : Split m) (U : Nat) :=
  ∃ t, Calls w F (plan d) 0 t ∧ Gap w F t U ∧ AtPort w F U ((2,-3),.north)

theorem sufficient (d : Split m) (c : Compatible m w) (hc : d.c < m)
    (s : Supplied w F d t) :
    AlignedWalk w d (t + (12*(m+2)-21)) F ∧
    Highway (fun i => orbit w (t + (12*(m+2)-21) + i)) (Lift.period m) (twice F.unit) := by
  obtain ⟨j,v,a,p⟩ := s
  have start : Counts w F 0 (fun _ => 0) := by intro x _;rfl
  have counts := stay a (execute (load d hc) c start v)
  have here : Site w F t ((2,-3),.north) (s14 d) :=
    ⟨p.1,p.2,fun x z => (counts x z).trans (target d hc x z)⟩
  have e := ((Peel.short d hc) w F (t + (12*(m+2)-21)) c).1.mpr ⟨t,rfl,here⟩
  have raw : RawEntry w d (t + (12*(m+2)-21)) F := ⟨e.cell,e.face,e.visits⟩
  exact ⟨Reachability.realised raw.lift c,Lift.carried raw.lift c⟩

#print axioms execute
#print axioms sufficient
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
