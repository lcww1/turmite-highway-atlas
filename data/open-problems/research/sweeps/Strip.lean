import TurmiteLean.Highways.Memory.Common

/-! Three passages through an arbitrary number of columns, in the normalised frame. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Strip
open Memory

inductive Phase where
  | out | back | finish

def heading : Phase → Side
  | .back => .west
  | _ => .east

def dx : Phase → Int
  | .back => -1
  | _ => 1

def ordinate (p : Phase) (q : Bool) (y : Int) :=
  match p with
  | .finish => if q then y else y+1
  | _ => if q then y else y-1

def Pose (p : Phase) (q : Bool) (x y : Int) (s : State) : Prop :=
  s.cell = (x,ordinate p q y) ∧ s.heading = heading p

def Colours (s : State) (x y : Int) (a b c : Nat) : Prop :=
  s.symbols (x,y+1) = a ∧ s.symbols (x,y) = b ∧ s.symbols (x,y-1) = c

def before (p : Phase) (s : State) (x y : Int) : Prop :=
  match p with
  | .out => Colours s x y 4 5 8
  | .back => Colours s x y 4 6 9
  | .finish => Colours s x y 4 7 10

def after (p : Phase) (s : State) (x y : Int) : Prop :=
  match p with
  | .out => Colours s x y 4 6 9
  | .back => Colours s x y 4 7 10
  | .finish => Colours s x y 5 8 10

structure Rule (w : Word) : Prop where
  len : w.turns.length = 21
  e : w.turns[4]?.getD .left = .right
  f : w.turns[5]?.getD .left = .right
  g : w.turns[6]?.getD .left = .left
  h : w.turns[7]?.getD .left = .left
  i : w.turns[8]?.getD .left = .left
  j : w.turns[9]?.getD .left = .right

variable {w : Word} {s : State}

def Inside (x y : Int) (z : Cell) : Prop := z.1 = x ∧ y-1 ≤ z.2 ∧ z.2 ≤ y+1

theorem column (r : Rule w) {p : Phase} {q : Bool} {x y : Int}
    (pose : Pose p q x y s) (col : before p s x y) :
    let t := step w (step w s)
    Inside x y s.cell ∧ Inside x y (step w s).cell ∧
    Pose p (!q) (x+dx p) y t ∧ after p t x y ∧
    ∀ z, ¬ Inside x y z → t.symbols z = s.symbols z := by
  suffices core : Inside x y s.cell ∧ Inside x y (step w s).cell ∧
      Pose p (!q) (x+dx p) y (step w (step w s)) ∧ after p (step w (step w s)) x y by
    refine ⟨core.1,core.2.1,core.2.2.1,core.2.2.2,fun z hz => ?_⟩
    have a : z ≠ s.cell := fun h => hz (h.symm ▸ core.1)
    have b : z ≠ (step w s).cell := fun h => hz (h.symm ▸ core.2.1)
    simp only [step] at b ⊢
    split
    · contradiction
    rfl
  obtain ⟨u,v⟩ := pose
  have h₁ : y+1 ≠ y-1 := by omega
  have h₂ : y-1 ≠ y+1 := by omega
  cases p <;> cases q <;>
    simp only [before,Colours] at col <;> rcases col with ⟨a,b,c⟩ <;>
    simp only [step,State.read,Inside,Pose,heading,ordinate,dx,after,Colours,u,v,a,b,c,
      r.e,r.f,r.g,r.h,r.i,r.j,r.len,Parity.turn,Parity.turnLeft,Parity.turnRight,
      neighbour,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;>
    simp [h₁,h₂,show y ≠ y-1 by omega, show y-1 ≠ y by omega,
      show y ≠ y+1 by omega,show y+1 ≠ y by omega,b,r.e,r.f,r.g,r.h,r.i,r.j] <;> try omega

def loc (p : Phase) (x : Int) (i : Nat) : Int := x + dx p * i

theorem shift (p : Phase) (x : Int) (i : Nat) :
    loc p (x + dx p) i = loc p x (i+1) := by
  cases p <;> simp [loc,dx] <;> omega

theorem away (p : Phase) (x : Int) (i : Nat) : loc p x (i+1) ≠ x := by
  cases p <;> simp [loc,dx] <;> omega

def flip (q : Bool) : Nat → Bool
  | 0 => q
  | i+1 => flip (!q) i

def Zone (p : Phase) (x y : Int) (n : Nat) (z : Cell) :=
  ∃ i < n, Inside (loc p x i) y z

theorem same {p : Phase} {s t : State} {u y : Int}
    (eq : ∀ z, Inside u y z → t.symbols z = s.symbols z) :
    (before p t u y ↔ before p s u y) ∧ (after p t u y ↔ after p s u y) := by
  have a := eq (u,y+1) (by unfold Inside; dsimp; omega)
  have b := eq (u,y) (by unfold Inside; dsimp; omega)
  have c := eq (u,y-1) (by unfold Inside; dsimp; omega)
  cases p <;> simp [before,after,Colours,a,b,c]

theorem two (w : Word) (s : State) (i : Nat) :
    walk w s (i+2) = walk w (step w (step w s)) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step w) ih

theorem passage (r : Rule w) {p : Phase} {q : Bool} {x y : Int} (n : Nat)
    (pose : Pose p q x y s)
    (cols : ∀ i < n, before p s (loc p x i) y) :
    Pose p (flip q n) (loc p x n) y (walk w s (2*n)) ∧
    (∀ i < n, after p (walk w s (2*n)) (loc p x i) y) ∧
    (∀ z, ¬ Zone p x y n z → ink w s (2*n) z = s.symbols z) ∧
    ∀ t < 2*n, Zone p x y n (pos w s t) := by
  have zero (a : Int) : loc p a 0 = a := by simp [loc]
  induction n generalizing s x q with
  | zero => simp [walk,zero,flip,ink,pose]
  | succ n ih =>
    let t := step w (step w s)
    obtain ⟨a,b,c,d,e⟩ := column r pose (by simpa only [zero] using cols 0 (by omega))
    have rest : ∀ i < n, before p t (loc p (x+dx p) i) y := by
      intro i hi
      rw [shift]
      apply (same (p:=p) (s:=s) (t:=t) (u:=loc p x (i+1)) (y:=y)
        (fun z hz => e z (fun h => away p x i (hz.1.symm.trans h.1)))).1.mpr
      exact cols (i+1) (by omega)
    obtain ⟨finish,post,frame,zone⟩ := ih c rest
    have lift (z : Cell) (h : Zone p (x+dx p) y n z) : Zone p x y (n+1) z := by
      obtain ⟨i,hi,hz⟩ := h
      rw [shift] at hz
      exact ⟨i+1,by omega,hz⟩
    have here (z : Cell) (hz : Inside x y z) : Zone p x y (n+1) z :=
      ⟨0,by omega,by rwa [zero]⟩
    unfold ink
    rw [Nat.mul_succ,two]
    refine ⟨?_,?_,?_,?_⟩
    · rwa [flip,← shift]
    · intro i hi
      cases i with
      | zero =>
        rw [zero]
        apply (same (p:=p) (s:=t) (t:=walk w t (2*n)) (u:=x) (y:=y)
          (fun z hz => frame z (by
            rintro ⟨k,_,hk⟩
            rw [shift] at hk
            exact away p x k (hk.1.symm.trans hz.1)))).2.mpr
        exact d
      | succ i => rw [← shift]; exact post i (by omega)
    · intro z hz
      exact (frame z (fun h => hz (lift z h))).trans (e z (fun h => hz (here z h)))
    · intro k hk
      match k with
      | 0 => exact here _ a
      | 1 => exact here _ b
      | k+2 =>
        unfold pos
        rw [two]
        exact lift _ (zone k (by omega))

#print axioms passage

#print axioms column
end TurmiteLean.Highways.Strip
