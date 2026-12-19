import Exchange

/-! First-return excursions. The three reads at the common cell consist
of the first turn, the turn between the loops and the turn after both.
A swap changes exactly two reads there, even with intersecting interiors. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability Exchange
namespace Hub

def incoming : Rotor → Side → Side
  | .left, h => Parity.turn .right h
  | .right, h => Parity.turn .left h

theorem undo (r : Rotor) (h : Side) : incoming r (Parity.turn r h) = h := by
  cases r <;> cases h <;> rfl

theorem localExit (h : Side) (u v m n r s : Rotor) :
    u ≠ v →
    (Parity.turn r (incoming n (Parity.turn u h)) =
       Parity.turn s (incoming m (Parity.turn v h)) ↔
      (m = n ↔ r ≠ s)) := by
  cases h <;> cases u <;> cases v <;> cases m <;> cases n <;> cases r <;> cases s <;> decide

variable {w v : Word} {g : Tape} {p : Cell} {h a b c d : Side} {xs ys : List Cell}

theorem rank (g : Tape) (p : Cell) (zs : List Cell) (hp : p ∉ zs) :
    after g (p::zs) p = g p + 1 := by
  simp [after,List.count_eq_zero_of_not_mem hp]

def Switch (w v : Word) (k : Nat) : Prop :=
  letter w k ≠ letter v k ∧
    (letter w (k+1) = letter v (k+1) ↔ letter w (k+2) ≠ letter v (k+2))

/-- The direction test at exit is equivalent to changing one of the
    final two letters, provided the two loops have already been exchanged. -/
theorem exit_iff (x : Loop w g p h a b xs) (y : Loop w (after g (p::xs)) p b c d ys)
    (u : Loop v g p h c d ys) (z : Loop v (after g (p::ys)) p d a b xs)
    (f : p ∉ xs) (e : p ∉ ys) (different : a ≠ c) :
    (dir w (after (after g (p::xs)) (p::ys)) p d =
       dir v (after (after g (p::xs)) (p::ys)) p b) ↔ Switch w v (g p) := by
  have X := x.1
  have Y := y.1
  have U := u.1
  have Z := z.1
  unfold Exchange.dir at X Y U Z ⊢
  rw [rank _ _ _ f] at Y
  rw [rank _ _ _ e] at Z
  have first : letter w (g p) ≠ letter v (g p) := by
    intro E
    rw [E,U] at X
    exact different X.symm
  have B : b = incoming (letter w (g p+1)) (Parity.turn (letter v (g p)) h) := by
    rw [U,← Y,undo]
  have D : d = incoming (letter v (g p+1)) (Parity.turn (letter w (g p)) h) := by
    rw [X,← Z,undo]
  rw [rank _ _ _ e,rank _ _ _ f,B,D,localExit _ _ _ _ _ _ _ first]
  exact (and_iff_right first).symm

theorem join (left : At w t p h g) (right : At v t p h g)
    (x : Loop w g p h a b xs) (y : Loop w (after g (p::xs)) p b c d ys)
    (l : dir v g p h = c) (k : dir v (after g (p::ys)) p d = a)
    (ux : Fits w v (inc g p) (inc (after g (p::ys)) p) xs)
    (uy : Fits w v (inc (after g (p::xs)) p) (inc g p) ys)
    (f : p ∉ xs) (e : p ∉ ys) (different : a ≠ c) (sw : Switch w v (g p)) :
    let T := t + xs.length + ys.length + 3
    (orbit w T).cell = (orbit v T).cell ∧ (orbit w T).heading = (orbit v T).heading ∧
      ∀ q, FreeTurn.count w q T = FreeTurn.count v q T := by
  obtain ⟨u,z⟩ := (criterion x y).mpr ⟨l,k,ux,uy⟩
  exact reunion left right x y l k ux uy ((exit_iff x y u z f e different).mpr sw)

#print axioms exit_iff
#print axioms join
end Hub
