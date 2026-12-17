import Stencil

/-! An isolated protected region. Each trip begins at the specified inlet.
Only the exterior may choose the next inlet. The interior action uses
the forced prefix, including every physical move of a circuit. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def put (f : Tape) (x : Cell) (k : Nat) : Tape :=
  fun y => if y=x then f y+k else f y

inductive Run (m : Nat) : Pose → Tape → Pose → Tape → Nat → Prop where
  | stop (p : Pose) (f : Tape) : Run m p f p f 0
  | step (p : Pose) (f : Tape) (l : Rotor) (h : zone p.1) (e : room m l (f p.1 + 1)) :
    Run m p f (Peel.forward p l) (put f p.1 1) 1
  | seq {p q r : Pose} {f g u : Tape} {j k : Nat} : Run m p f q g j → Run m q g r u k → Run m p f r u (j+k)

theorem Run.valid (h : Run m p f q g j) : Pull m q g p f j := by
  induction h with
  | stop => exact Peel.refl _ _ _
  | step p f l z e =>
    have a := Peel.one (m:=m) p (put f p.1 1) l z (by simpa [put] using e)
    have b : erase (put f p.1 1) p.1 1 = f := by
      funext y
      by_cases h : y=p.1 <;> simp [put,erase,h]
    rw [b] at a
    exact a
  | seq _ _ a b => rw [Nat.add_comm]; exact Peel.join b a

def ok (m : Nat) (f : Tape) (k : Nat) (p : Pose) : Prop :=
  zone p.1 ∧ ∀ i < k, room m .left (f p.1+i+1)

def quad (f : Tape) (p q r s : Pose) (k : Nat) :=
  put (put (put (put f p.1 k) q.1 k) r.1 k) s.1 k

theorem cycles (m : Nat) (p q r s : Pose) (f : Tape) (k : Nat)
    (a : Peel.forward p .left = q) (b : Peel.forward q .left = r)
    (c : Peel.forward r .left = s) (d : Peel.forward s .left = p)
    (pq : q.1 ≠ p.1) (pr : r.1 ≠ p.1) (ps : s.1 ≠ p.1)
    (qr : r.1 ≠ q.1) (qs : s.1 ≠ q.1) (rs : s.1 ≠ r.1)
    (P : ok m f k p) (Q : ok m f k q) (R : ok m f k r) (S : ok m f k s) :
    Run m p f p (quad f p q r s k) (4*k) := by
  induction k with
  | zero =>
    have e : quad f p q r s 0 = f := by funext x; simp [quad,put]
    rw [e,Nat.mul_zero]
    exact .stop _ _
  | succ i ih =>
    have h := ih ⟨P.1,fun j hj => P.2 j (by omega)⟩ ⟨Q.1,fun j hj => Q.2 j (by omega)⟩
      ⟨R.1,fun j hj => R.2 j (by omega)⟩ ⟨S.1,fun j hj => S.2 j (by omega)⟩
    let v := quad f p q r s i
    have x := Run.step (m:=m) p v .left P.1
      (by simpa [v,quad,put,Ne.symm pq,Ne.symm pr,Ne.symm ps] using P.2 i (by omega))
    have y := Run.step (m:=m) q (put v p.1 1) .left Q.1
      (by simpa [v,quad,put,pq,Ne.symm qr,Ne.symm qs] using Q.2 i (by omega))
    have z := Run.step (m:=m) r (put (put v p.1 1) q.1 1) .left R.1
      (by simpa [v,quad,put,pr,qr,Ne.symm rs] using R.2 i (by omega))
    have w := Run.step (m:=m) s (put (put (put v p.1 1) q.1 1) r.1 1) .left S.1
      (by simpa [v,quad,put,ps,qs,rs] using S.2 i (by omega))
    rw [a] at x
    rw [b] at y
    rw [c] at z
    rw [d] at w
    have h' := ((((h.seq x).seq y).seq z).seq w)
    have e : put (put (put (put v p.1 1) q.1 1) r.1 1) s.1 1 = quad f p q r s (i+1) := by
      funext u
      simp only [v,quad,put]
      grind
    rw [e] at h'
    rw [Nat.mul_succ]
    exact h'

structure Leg where
  inlet : Pose
  outlet : Pose
  ticks : Nat

def boundary (p : Pose) := zone p.1 ∧ ¬zone (neighbour p.1 (Parity.turn .left (Parity.turn .left p.2)))
instance (p : Pose) : Decidable (boundary p) := by unfold boundary; infer_instance

inductive Build (m : Nat) : Tape → List Leg → Tape → Prop where
  | nil (g : Tape) : Build m g [] g
  | once {f g : Tape} {p q : Pose} {k : Nat} (hp : boundary p) (hq : ¬ zone q.1) (h : Run m p f q g k) :
      Build m f [⟨p,q,k⟩] g
  | join {f g u : Tape} {v w : List Leg} : Build m f v g → Build m g w u → Build m f (v ++ w) u

theorem more (i : Nat) (z : Leg) :
    List.replicate (i+1) z = List.replicate i z ++ [z] := by
  induction i with
  | zero => rfl
  | succ i h => rw [List.replicate_succ]; conv => lhs; arg 2; rw [h]
                rw [← List.cons_append, ← List.replicate_succ]

theorem singles (m : Nat) (p : Pose) (f : Tape) (k : Nat)
    (a : boundary p) (b : ¬zone (Peel.forward p .left).1) (P : ok m f k p) :
    Build m f (List.replicate k ⟨p,Peel.forward p .left,1⟩) (put f p.1 k) := by
  induction k with
  | zero =>
    have e : put f p.1 0 = f := by funext x;simp [put]
    rw [e]
    exact .nil _
  | succ i ih =>
    have h := ih ⟨P.1,fun j hj => P.2 j (by omega)⟩
    have x := Run.step (m:=m) p (put f p.1 i) .left P.1
      (by simpa [put] using P.2 i (by omega))
    have z := h.join (.once a b x)
    have e : put (put f p.1 i) p.1 1 = put f p.1 (i+1) := by
      funext u; simp only [put]; split <;> simp_all [Nat.add_assoc]
    rw [e] at z
    rw [more]
    exact z

theorem doubles (m : Nat) (p q : Pose) (f : Tape) (k : Nat)
    (a : boundary p) (b : ¬zone (Peel.forward q .left).1) (c : Peel.forward p .left = q)
    (pq : q.1 ≠ p.1) (P : ok m f k p) (Q : ok m f k q) :
    Build m f (List.replicate k ⟨p,Peel.forward q .left,2⟩) (put (put f p.1 k) q.1 k) := by
  induction k with
  | zero =>
    have e : put (put f p.1 0) q.1 0 = f := by funext x;simp [put]
    rw [e]
    exact .nil _
  | succ i ih =>
    have h := ih ⟨P.1,fun j hj => P.2 j (by omega)⟩ ⟨Q.1,fun j hj => Q.2 j (by omega)⟩
    let v := put (put f p.1 i) q.1 i
    have x := Run.step (m:=m) p v .left P.1
      (by simpa [v,put,Ne.symm pq] using P.2 i (by omega))
    have y := Run.step (m:=m) q (put v p.1 1) .left Q.1
      (by simpa [v,put,pq] using Q.2 i (by omega))
    rw [c] at x
    have z := h.join (.once a b (x.seq y))
    have e : put (put v p.1 1) q.1 1 = put (put f p.1 (i+1)) q.1 (i+1) := by
      funext u; simp only [v,put]; grind
    rw [e] at z
    rw [more]
    exact z

#print axioms Run.valid
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
