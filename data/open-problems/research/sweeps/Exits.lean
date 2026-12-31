import Windows
import TurmiteLean.Highways.Memory.NoTrap

/-! A first-exit safety test. The two numerical replays remain external. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory
variable {w : Word} {s : State}

def FirstExit (w : Word) (s : State) (cells : List Cell) (a b : ℕ) : Prop :=
  a ≤ b ∧ pos w s b ∉ cells ∧ ∀ j, a ≤ j → j < b → pos w s j ∈ cells

theorem first_exit (both : Mixed w) (valid : Valid w s) (cells : List Cell) (a : ℕ) :
    ∃ b, FirstExit w s cells a b := by
  have ex := escapes both valid a cells
  obtain ⟨ha,hb⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,ha,hb,?_⟩
  intro j hj before
  by_contra miss
  exact Nat.find_min ex before ⟨hj,miss⟩

theorem travel (w : Word) (s : State) (e : Side) (a k : ℕ) :
    coord e (pos w s (a+k)) ≤ coord e (pos w s a) + (k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have := (unit w s e (a+k)).2
    omega

/-- A finite box at each release, possibly different at every stage.
Only the first exit needs a safety proof. Its time is never prescribed.
The parameter n counts stages, beginning at zero. -/
theorem exit_plateaux (both : Mixed w) (valid : Valid w s)
    (e : Side) (ready : ℕ → ℕ → Prop) (box : ℕ → List Cell)
    (start : ∃ a, ready 0 a)
    (inside : ∀ n a, ready n a → ∀ z ∈ box n, size (delta s.cell z) ≤ radius w s a)
    (safe : ∀ n a b, ready n a → FirstExit w s (box n) a b →
      coord e (pos w s a) + (n:ℤ) + 1 ≤ coord e (pos w s b) ∧
      ∃ c ≥ b, ready (n+1) c) :
    LongPlateaux w s := by
  have progress (n a : ℕ) (h : ready n a) :
      ∃ b, a+n < b ∧ FirstExit w s (box n) a b ∧ ∃ c ≥ b, ready (n+1) c := by
    obtain ⟨b,hb⟩ := first_exit both valid (box n) a
    obtain ⟨far,next⟩ := safe n a b h hb
    have dist := travel w s e a (b-a)
    rw [Nat.add_sub_of_le hb.1] at dist
    exact ⟨b,by omega,hb,next⟩
  have reached (n : ℕ) : ∃ a ≥ n, ready n a := by
    induction n with
    | zero =>
      obtain ⟨a,h⟩ := start
      exact ⟨a,Nat.zero_le _,h⟩
    | succ n ih =>
      obtain ⟨a,_,h⟩ := ih
      obtain ⟨b,far,_,c,hc,r⟩ := progress n a h
      exact ⟨c,by omega,r⟩
  apply box_passages
  intro L T
  obtain ⟨a,ha,h⟩ := reached (L+T)
  obtain ⟨b,far,out,_⟩ := progress (L+T) a h
  exact ⟨a,by omega,b,by omega,fun u hu ub => inside _ _ h _ (out.2.2 u hu ub)⟩

#print axioms first_exit
#print axioms exit_plateaux
end TurmiteLean.Highways.Velocity
