import CheckPrefix

/-!
A local criterion for interchanging two closed excursions of a blank ant.
A list records departure cells in order. Repetitions and intersections
are allowed. The counts are unreduced, so the two word lengths may differ.
-/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace Exchange
open Reachability

def inc (g : Tape) (p : Cell) : Tape := fun z => g z + if z = p then 1 else 0
def after (g : Tape) (xs : List Cell) : Tape := fun z => g z + xs.count z
def dir (w : Word) (g : Tape) (p : Cell) (h : Side) := Parity.turn (letter w (g p)) h

theorem more (g : Tape) (p : Cell) (xs : List Cell) :
    after g (p::xs) = after (inc g p) xs := by
  funext z
  by_cases b : z=p <;> simp [after,inc,b,Ne.symm,Nat.add_comm,Nat.add_left_comm]

theorem commute (g : Tape) (xs ys : List Cell) :
    after (after g xs) ys = after (after g ys) xs := by
  funext z
  simp [after,Nat.add_right_comm]

def Route (w : Word) (g : Tape) (p : Cell) (h : Side) (q : Cell) (r : Side) : List Cell → Prop
  | [] => p = q ∧ h = r
  | z::xs => p=z ∧ Route w (inc g z) (neighbour z (dir w g z h)) (dir w g z h) q r xs

/-- The comparison at each cell uses only its interval of departure ranks. -/
def Fits (w v : Word) (g f : Tape) (xs : List Cell) : Prop :=
  ∀ z, ∀ i < xs.count z, letter w (g z+i) = letter v (f z+i)

variable {w v : Word} {g f : Tape} {p q : Cell} {h r : Side} {xs ys : List Cell}

theorem peel (p : Cell) : Fits w v g f (p::xs) ↔
    letter w (g p) = letter v (f p) ∧ Fits w v (inc g p) (inc f p) xs := by
  constructor
  · intro a
    constructor
    · exact a p 0 (by simp)
    · intro z i hi
      by_cases b : z=p
      · subst z
        simpa [inc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          a p (i+1) (by simpa)
      · simpa [inc,b] using a z i (by simpa [Ne.symm b])
  · rintro ⟨a,b⟩ z i hi
    by_cases e : z=p
    · subst z
      cases i with
      | zero => exact a
      | succ i =>
        simpa [inc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          b p i (by simpa using hi)
    · simpa [inc,e] using b z i (by simpa [Ne.symm e] using hi)

theorem first (u : Route w g p h q r xs) (a : Route v f p h q r xs) :
    Fits w v g f xs := by
  induction xs generalizing g f p h with
  | nil => simp [Fits]
  | cons z xs ih =>
    rw [Route] at u a
    have e : neighbour z (dir w g z h) = neighbour z (dir v f z h) := by
      cases xs <;> rw [Route] at u a <;> exact u.2.1.trans a.2.1.symm
    have b : letter w (g z) = letter v (f z) := by
      unfold dir at e
      generalize letter w (g z) = x at *
      generalize letter v (f z) = y at *
      cases h <;> cases x <;> cases y <;>
        simp [neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] at e ⊢ <;> omega
    have c : dir w g z h = dir v f z h := by rw [dir,dir,b]
    rw [c] at u
    exact (peel z).mpr ⟨b,ih u.2 a.2⟩

theorem transfer (u : Route w g p h q r xs) (b : Fits w v g f xs) : Route v f p h q r xs := by
  induction xs generalizing g f p h with
  | nil => exact u
  | cons z xs ih =>
    obtain ⟨a,c⟩ := (peel z).mp b
    have e : dir w g z h = dir v f z h := by rw [dir,dir,a]
    rw [Route,e] at u
    exact ⟨u.1,ih u.2 c⟩

structure At (w : Word) (t : Nat) (p : Cell) (h : Side) (g : Tape) : Prop where
  cell : (orbit w t).cell = p
  heading : (orbit w t).heading = h
  counts : ∀ z, FreeTurn.count w z t = g z

variable {t : Nat}
theorem step_at (u : At w t p h g) :
    At w (t+1) (neighbour p (dir w g p h)) (dir w g p h) (inc g p) := by
  have e : (orbit w t).read = g p % w.turns.length := by
    rw [State.read,u.cell,FreeTurn.symbol,u.counts]
  constructor
  · simp only [orbit,step,u.cell,u.heading,e,dir,letter]
  · simp only [orbit,step,u.cell,u.heading,e,dir,letter]
  · intro z
    rw [FreeTurn.count,u.cell,u.counts,inc]

theorem follow (a : At w t p h g) (u : Route w g p h q r xs) :
    At w (t+xs.length) q r (after g xs) := by
  induction xs generalizing p h g t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := u
    rw [show after g [] = g by funext z;simp [after]]
    exact a
  | cons z xs ih =>
    obtain ⟨rfl,b⟩ := u
    rw [List.length_cons,more,show t+(xs.length+1)=t+1+xs.length by omega]
    exact ih (step_at a) b

/-- The initial turn at the common cell is treated separately, since
    the incoming heading may change when a block moves. -/
def Loop (w : Word) (g : Tape) (p : Cell) (h a b : Side) (xs : List Cell) : Prop :=
  dir w g p h = a ∧ Route w (inc g p) (neighbour p a) a p b xs

variable {a b c d : Side}
theorem loop_run (l : Loop w g p h a b xs) : Route w g p h p b (p::xs) := by
  rw [Route,l.1]
  exact ⟨rfl,l.2⟩

theorem criterion (x : Loop w g p h a b xs) (y : Loop w (after g (p::xs)) p b c d ys) :
    (Loop v g p h c d ys ∧ Loop v (after g (p::ys)) p d a b xs) ↔
    (dir v g p h = c ∧ dir v (after g (p::ys)) p d = a ∧
     Fits w v (inc g p) (inc (after g (p::ys)) p) xs ∧
     Fits w v (inc (after g (p::xs)) p) (inc g p) ys) := by
  constructor
  · rintro ⟨l,k⟩
    exact ⟨l.1,k.1,first x.2 k.2,first y.2 l.2⟩
  · rintro ⟨l,k,u,z⟩
    exact ⟨⟨l,transfer y.2 z⟩,⟨k,transfer x.2 u⟩⟩

theorem reunion (u : At w t p h g) (v0 : At v t p h g)
    (x : Loop w g p h a b xs) (y : Loop w (after g (p::xs)) p b c d ys)
    (l : dir v g p h = c) (k : dir v (after g (p::ys)) p d = a)
    (ux : Fits w v (inc g p) (inc (after g (p::ys)) p) xs)
    (uy : Fits w v (inc (after g (p::xs)) p) (inc g p) ys)
    (exit : dir w (after (after g (p::xs)) (p::ys)) p d =
            dir v (after (after g (p::xs)) (p::ys)) p b) :
    let T := t + xs.length + ys.length + 3
    (orbit w T).cell = (orbit v T).cell ∧ (orbit w T).heading = (orbit v T).heading ∧
      ∀ z, FreeTurn.count w z T = FreeTurn.count v z T := by
  obtain ⟨y',x'⟩ := (criterion x y).mpr ⟨l,k,ux,uy⟩
  have U := step_at (follow (follow u (loop_run x)) (loop_run y))
  have V := step_at (follow (follow v0 (loop_run y')) (loop_run x'))
  simp only [List.length_cons] at U V
  rw [commute g (p::ys) (p::xs)] at V
  rw [exit] at U
  let T := t+xs.length+ys.length+3
  rw [show t+(xs.length+1)+(ys.length+1)+1=T by unfold T;omega] at U
  rw [show t+(ys.length+1)+(xs.length+1)+1=T by unfold T;omega] at V
  exact ⟨U.cell.trans V.cell.symm,U.heading.trans V.heading.symm,
     fun z => (U.counts z).trans (V.counts z).symm⟩

#print axioms criterion
#print axioms reunion
end Exchange
