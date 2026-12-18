import Bridges
import TurmiteLean.Completion

/-! Reading a finite itinerary from cyclic colours. The same compatibility
test works for an initially empty lattice and for assigned exterior offsets. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Playback
open Lift Reachability

def script (p : Pose) : List Rotor → Cell → List Rotor
  | [], _ => []
  | r :: rs, x =>
      let later := script (Peel.forward p r) rs x
      if x = p.1 then r :: later else later

def reads (w : Word) (i : Nat) : List Rotor → Prop
  | [] => True
  | r :: rs => letter w i = r ∧ reads w ((i+1)%w.turns.length) rs

def ready (w : Word) (s : State) (rs : List Rotor) :=
  ∀ x, reads w (s.symbols x) (script (s.cell,s.heading) rs x)

def proper (w : Word) (s : State) := ∀ x, s.symbols x < w.turns.length

theorem consume {w : Word} {s : State} {r : Rotor} {rs : List Rotor}
    (h : ready w s (r :: rs)) (v : proper w s) :
    w.turns[s.read]?.getD .left = r ∧ proper w (step w s) ∧ ready w (step w s) rs := by
  have k := h s.cell
  simp [script,reads,letter,Nat.mod_eq_of_lt (v s.cell)] at k
  have z : w.turns[s.read]?.getD .left = r := k.1
  refine ⟨z,?_,?_⟩
  · intro x
    simp only [step]
    split
    · exact Nat.mod_lt _ (Nat.zero_lt_of_lt (v x))
    · exact v x
  · intro x
    simp only [step,z]
    by_cases e : x = s.cell
    · subst x
      rw [ite_eq_left rfl]
      exact k.2
    · have a := h x
      simp only [script,e,↓reduceIte] at a
      rw [ite_eq_right e]
      exact a

def plays (w : Word) (s : State) : List Rotor → Prop
  | [] => True
  | r :: rs => w.turns[s.read]?.getD .left = r ∧ plays w (step w s) rs

theorem execute {w : Word} {s : State} {rs : List Rotor}
    (h : ready w s rs) (v : proper w s) : plays w s rs := by
  induction rs generalizing s with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨z,q,a⟩ := consume h v
    exact ⟨z,ih a q⟩

theorem interval (w : Word) (a b c : List Rotor) (e : w.turns = a ++ b ++ c) :
    reads w a.length b := by
  induction b generalizing a with
  | nil => trivial
  | cons r b ih =>
    have l : a.length < w.turns.length := by simp [e]
    rw [reads,letter,Nat.mod_eq_of_lt l]
    constructor
    · rw [e,List.getElem?_append_left (by simp)]
      simp
    · by_cases y : a.length+1 < w.turns.length
      · rw [Nat.mod_eq_of_lt y]
        simpa using ih (a++[r]) (by simp [e])
      · have z : b.length = 0 := by rw [e] at y; simp only [List.length_append,List.length_cons] at y; omega
        rw [List.length_eq_zero_iff.mp z]
        trivial

#print axioms execute
#print axioms interval
end TurmiteLean.Highways.SingleRight.Second.Atlas.Playback
