import ReadLL

/-! A variable-length family of free reads on the all-left branch. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
open FreeTurn (symbol limit needed p1 p2 p3 addFour distinct Line Board init)
open Reachability (letter)
variable {B m i q : Nat} {w : Word} {p : Cell} {h : Side} {g : Tape}

def corridor (w : Word) (m B x q : Nat) :=
  ∀ j < q, x+j < limit m+B ∧ letter w (x+j) = .left

theorem At.walk (s : At B w m i p h g) (room : g p < limit m+B)
    {r : Rotor} (turn : letter w (g p) = r) :
    let e := Parity.turn r h
    At B w m (i+1) (neighbour p e) e (put g p (g p+1)) := by
  have b : w.turns[(orbit w i).read]?.getD .left = r := by
    rw [State.read,s.position,symbol,s.history]
    exact turn
  refine ⟨?_,?_,?_,?_⟩
  · simp only [orbit,step,b,s.position,s.dir]
  · simp only [orbit,step,b,s.dir]
  · intro z
    simp only [FreeTurn.count,s.position,s.history,put]
    split <;> simp_all
  · intro j hj
    by_cases e : j=i
    · subst j; rw [s.position,s.history];exact room
    · exact s.earlier j (by omega)

local notation "L" => Parity.turnLeft

theorem At.circuits (s : At B w m i p h g) (q : Nat)
    (ra : corridor w m B (g p) q) (rb : corridor w m B (g (p1 p h)) q)
    (rc : corridor w m B (g (p2 p h)) q) (rd : corridor w m B (g (p3 p h)) q) :
    At B w m (i+4*q) p h (addFour g p (p1 p h) (p2 p h) (p3 p h) q) := by
  induction q with
  | zero =>
    have e : addFour g p (p1 p h) (p2 p h) (p3 p h) 0 = g := by
      funext z; simp [addFour]
    rw [e,Nat.mul_zero,Nat.add_zero]
    exact s
  | succ q ih =>
    let b := p1 p h
    let c := p2 p h
    let d := p3 p h
    obtain ⟨ab,ac,ad,bc,bd,cd,back⟩ := distinct p h
    have last {x : Nat} (a : corridor w m B x (q+1)) := a q (Nat.lt_succ_self _)
    have prev {x : Nat} (a : corridor w m B x (q+1)) : corridor w m B x q := fun j hj => a j (by omega)
    have a := ih (prev ra) (prev rb) (prev rc) (prev rd)
    let f := addFour g p b c d q
    change At B w m (i+4*q) p h f at a
    let g₁ := put f p (f p+1)
    let g₂ := put g₁ b (g₁ b+1)
    let g₃ := put g₂ c (g₂ c+1)
    have a0 : f p = g p + q := by simp [f,addFour]
    have a1 : g₁ b = g b + q := by simp [g₁,put,f,addFour,b,Ne.symm ab]
    have a2 : g₂ c = g c + q := by simp [g₂,g₁,put,f,addFour,b,c,Ne.symm ac,Ne.symm bc]
    have a3 : g₃ d = g d + q := by simp [g₃,g₂,g₁,put,f,addFour,b,c,d,Ne.symm ad,Ne.symm bd,Ne.symm cd]
    have s1 : At B w m (i+4*q+1) b (L h) g₁ :=
      a.walk (a0.symm ▸ (last ra).1) (r:=.left) (a0.symm ▸ (last ra).2)
    have s2 : At B w m (i+4*q+2) c (L (L h)) g₂ :=
      s1.walk (a1.symm ▸ (last rb).1) (r:=.left) (a1.symm ▸ (last rb).2)
    have s3 : At B w m (i+4*q+3) d (L (L (L h))) g₃ :=
      s2.walk (a2.symm ▸ (last rc).1) (r:=.left) (a2.symm ▸ (last rc).2)
    have s4 : At B w m (i+4*q+4) (neighbour d (L (L (L (L h))))) (L (L (L (L h)))) (put g₃ d (g₃ d+1)) :=
      s3.walk (a3.symm ▸ (last rd).1) (r:=.left) (a3.symm ▸ (last rd).2)
    have e : put g₃ d (g₃ d+1) = addFour g p b c d (q+1) := by
      funext z
      by_cases a' : z=p
      · subst z; simp [put,g₃,g₂,g₁,ab,ac,ad,f,addFour,b,c,d,Nat.add_assoc]
      by_cases b' : z=b
      · subst z; simp [put,g₃,g₂,bc,bd,b,c,d,a1,Nat.add_assoc,addFour]
      by_cases c' : z=c
      · subst z; simp [put,g₃,cd,c,d,a2,Nat.add_assoc,addFour]
      by_cases d' : z=d
      · subst z; simp [put,a3,addFour,Nat.add_assoc]
      simp [put,g₃,g₂,g₁,f,addFour,a',b',c',d']
    rw [KernelMachine.cycle,e,show neighbour d h = p from back] at s4
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact s4

set_option maxRecDepth 250000
set_option maxHeartbeats 0

def pattern (s : Board) : Bool :=
  let p := s.head
  let h := s.dir
  decide (p = (-1,-2) ∧ h = .west ∧ s.time = ⟨3477,540⟩ ∧
    s.visits p = ⟨41,6⟩ ∧ s.visits (p1 p h) = ⟨36,5⟩ ∧
    s.visits (p2 p h) = ⟨34,5⟩ ∧ s.visits (p3 p h) = ⟨29,4⟩)

theorem start :
    (Indexed.run [.left,.left] ⟨7,1⟩ Indexed.start scriptLL).any (pattern ∘ Indexed.view) = true := by decide +kernel
#print axioms start
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
