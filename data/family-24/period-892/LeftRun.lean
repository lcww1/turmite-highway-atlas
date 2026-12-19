import Square

/-! One theorem for an unbounded number of ranks. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
open FreeTurn (symbol limit needed p1 p2 p3 addFour Line Board init)
open Reachability (letter)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
variable {w : Word} {n q : Nat}

theorem before (c : Lift.Compatible (n-2) w) (hn : 7 ≤ n)
    (free : ∀ j < q+2, letter w (limit (n-2)+j) = .left)
    (x a : Nat) (lo : a*n ≤ x+1) (hi : x+q+2 ≤ (a+1)*n)
    (range : x ≤ limit (n-2)+2) : corridor w (n-2) (q+2) x q := by
  intro j hj
  refine ⟨by omega,?_⟩
  by_cases l : x+j < limit (n-2)
  · have h := c (x+j) l
    rw [turn_rule] at h
    change letter w (x+j) = needed (n-2) (x+j) at h
    rw [h]
    have ne : (x+j)%(n-2+2) ≠ n-2 := by
      rw [show n-2+2=n by omega]
      by_cases e : x+j < a*n
      · have b := congrArg (· % n) (show x+j+1=a*n by omega)
        rw [Nat.mul_mod_left] at b
        intro same
        rw [← Nat.mod_add_mod,same,Nat.mod_eq_of_lt (by omega : n-2+1<n)] at b
        omega
      · rw [Nat.succ_mul] at hi
        let t := x+j-a*n
        rw [show x+j=t+a*n by unfold t;omega,Nat.add_mul_mod_self_right,
             Nat.mod_eq_of_lt (by unfold t;omega : t<n)]
        unfold t;omega
    simp [needed,ne]
  · simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt l)] using
      free (x+j-limit (n-2)) (by omega)

theorem left_run (n q : Nat) (hn : 7 ≤ n) (hq : q ≤ n-3)
    (c : Lift.Compatible (n-2) w)
    (free : ∀ j < q+2, letter w (limit (n-2)+j) = .left) :
    First (List.replicate (q+2) .left) w (n-2) (540*n-303+4*q) (-1,-2) .west := by
  have e : ∃ s, execute [.left,.left] ⟨7,1⟩ init scriptLL = some s ∧ pattern s = true := by
    have e := start
    cases a : Indexed.run [.left,.left] ⟨7,1⟩ Indexed.start scriptLL with
    | none => rw [a] at e; contradiction
    | some u =>
      rw [a] at e
      refine ⟨Indexed.view u,?_,e⟩
      rw [show init = Indexed.view Indexed.start from rfl,← Indexed.equiv,a];rfl
  obtain ⟨s,ex,b⟩ := e
  have len : (⟨7,1⟩ : Line).atK (n-7) = n-2+2 := by simp [Compression.Line.atK];omega
  have ini : Real 2 w (n-2) (n-7) init := by
    simp only [Real,init,FreeTurn.const,Compression.Line.atK,Nat.zero_mul,Nat.add_zero]
    exact ⟨rfl,rfl,fun _ => rfl,fun j h => by omega⟩
  have u : Real 2 w (n-2) (n-7) s := by
    apply accepted (f:=[.left,.left]) _ c len ini ex
    intro j hj
    change j < 2 at hj
    rw [free j (by omega)]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl
  let g := fun z => (s.visits z).atK (n-7)
  have a : At (q+2) w (n-2) (s.time.atK (n-7)) s.head s.dir g :=
    ⟨u.position,u.dir,u.history,fun i hi => Nat.lt_of_lt_of_le (u.earlier i hi) (by omega)⟩
  simp only [pattern,decide_eq_true_eq] at b
  obtain ⟨p,h,t,v0,v1,v2,v3⟩ := b
  have ts : s.time.atK (n-7) = 540*n-303 := by simp [t,Compression.Line.atK];omega
  have b0 : g s.head = limit (n-2)+2 := by unfold g;rw [v0];simp [limit,Compression.Line.atK];omega
  have b1 : g (p1 s.head s.dir) = 5*n+1 := by unfold g;rw [v1];simp [Compression.Line.atK];omega
  have b2 : g (p2 s.head s.dir) = 5*n-1 := by unfold g;rw [v2];simp [Compression.Line.atK];omega
  have b3 : g (p3 s.head s.dir) = 4*n+1 := by unfold g;rw [v3];simp [Compression.Line.atK];omega
  have r0 : corridor w (n-2) (q+2) (g s.head) q := by
    rw [b0]
    intro j hj
    rw [Nat.add_assoc]
    exact ⟨by omega, free _ (by omega)⟩
  have z := a.circuits q r0
    (before c hn free _ 5 (by omega) (by omega) (by unfold limit;omega))
    (before c hn free _ 5 (by omega) (by omega) (by unfold limit;omega))
    (before c hn free _ 4 (by omega) (by omega) (by unfold limit;omega))
  rw [ts] at z
  unfold First
  rw [List.length_replicate,← p,← h]
  have eq : FreeTurn.count w s.head (540*n-303+4*q) = limit (n-2)+(q+2) := by
    rw [z.history]
    simp [addFour,b0,Nat.add_assoc,Nat.add_comm 2 q]
  exact ⟨z.earlier,z.position,z.dir,eq,by rw [State.read,z.position,symbol,eq]⟩

#print axioms left_run
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
