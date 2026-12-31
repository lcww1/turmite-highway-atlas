import Windows

/-! Two- and three-row sweeps. The premise only describes old reads and turns. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity.Sweeps
open Memory
variable {w : Word} {s : State}

def short : List ℕ := [0,0,2,2]
def long : List ℕ := [0,0,1,3,1,1,2,1,3,3,3,2]

def action (c : ℕ) : Rotor := if c = 2 then .right else .left

def Reads (w : Word) (s : State) : ℕ → List ℕ → Prop
  | _, [] => True
  | t, c::cs => old w s t = c ∧ letter w c = action c ∧ Reads w s (t+1) cs

/-- A run of n consecutive pieces in arbitrary order, ending at time b. -/
inductive Run (w : Word) (s : State) (a : ℕ) : ℕ → ℕ → Prop
  | start : Run w s a 0 a
  | more {n t cs} : Run w s a n t → (cs = short ∨ cs = long) →
      Reads w s t cs → Run w s a (n+1) (t + cs.length)

/-- Relative projection on the leftward axis. The last departure reaches
the extreme, and every departure on that extreme reads nonzero. -/
def check (h : Side) : Side → ℤ → List ℕ → Bool
  | d, x, [] => decide (x = 2 ∧ d = h)
  | d, x, c::cs =>
    let d' := Parity.turn (action c) d
    decide (x ≤ 2 ∧ (x = 2 → c ≠ 0) ∧ (cs = [] → x = 2)) &&
      check h d' (x + coord (Parity.turnLeft h) (neighbour (0,0) d')) cs

theorem verified (h : Side) {cs : List ℕ} (choice : cs = short ∨ cs = long) :
    check h h 0 cs = true := by
  rcases choice with rfl | rfl <;> cases h <;> decide

def X (w : Word) (s : State) (h : Side) (t : ℕ) :=
  coord (Parity.turnLeft h) (pos w s t)

theorem sound (h : Side) (base : ℤ) (cs : List ℕ) (t : ℕ)
    (r : Reads w s t cs) (ok : check h (dir w s t) (X w s h t - base) cs = true) :
    dir w s (t+cs.length) = h ∧ X w s h (t+cs.length) = base+2 ∧
    ∀ j, t ≤ j → j < t+cs.length →
      X w s h j ≤ base+2 ∧ (X w s h j = base+2 → old w s j ≠ 0) ∧
        (j+1 = t+cs.length → X w s h j = base+2) := by
  induction cs generalizing t with
  | nil =>
    simp only [check, decide_eq_true_eq] at ok
    simp only [List.length_nil, Nat.add_zero]
    exact ⟨ok.2, by omega, fun j a b => by omega⟩
  | cons c cs ih =>
    obtain ⟨read,turn,tail⟩ := r
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have d : dir w s (t+1) = Parity.turn (action c) (dir w s t) := by
      rw [next_dir, read, turn]
    have step : X w s h (t+1) - base =
        X w s h t - base + coord (Parity.turnLeft h) (neighbour (0,0) (dir w s (t+1))) := by
      unfold X
      rw [next_pos]
      cases Parity.turnLeft h <;> cases dir w s (t+1) <;> simp only [coord,neighbour] <;> omega
    have recOk := ih (t+1) tail (by rw [step,d]; exact ok.2)
    rw [List.length_cons, show t+(cs.length+1) = t+1+cs.length by omega]
    refine ⟨recOk.1,recOk.2.1,fun j a b => ?_⟩
    by_cases e : j = t
    · subst j
      obtain ⟨le,nz,last⟩ := ok.1
      refine ⟨by omega,fun he => read.symm ▸ nz (by omega),fun he => ?_⟩
      have := last (List.length_eq_zero_iff.mp (by omega))
      omega
    · exact recOk.2.2 j (by omega) b

theorem bound {a n t : ℕ} (r : Run w s a n t) :
    a+n ≤ t ∧ dir w s t = dir w s a ∧
    (∀ j, a ≤ j → j < t → X w s (dir w s a) j ≤ X w s (dir w s a) t) ∧
    (0 < n → ∃ b ≥ a+(n-1), b < t ∧ old w s b ≠ 0 ∧
      ∀ j, a ≤ j → j < b → pos w s j ≠ pos w s b) := by
  induction r with
  | start => exact ⟨by omega,rfl,fun _ _ _ => by omega,by omega⟩
  | @more n u cs prev choice reads ih =>
    let h := dir w s a
    have len : 0 < cs.length := by rcases choice with rfl | rfl <;> decide
    have same : dir w s u = h := ih.2.1
    obtain ⟨heading,finish,all⟩ := sound h (X w s h u) cs u reads
      (by rw [same,sub_self]; exact verified h choice)
    have prior : ∀ j, a ≤ j → j < u → X w s h j ≤ X w s h u := ih.2.2.1
    have time := ih.1
    refine ⟨by omega,heading,?_,fun _ => ?_⟩
    · intro j aj je
      change X w s h j ≤ X w s h (u+cs.length)
      rw [finish]
      by_cases ju : j < u
      · have := prior j aj ju
        omega
      · exact (all j (by omega) je).1
    · have existsHit : ∃ b, u ≤ b ∧ b < u+cs.length ∧ X w s h b = X w s h u + 2 := by
        exact ⟨u+cs.length-1,by omega,by omega,
          (all _ (by omega) (by omega)).2.2 (by omega)⟩
      obtain ⟨ub,bt,hit⟩ := Nat.find_spec existsHit
      refine ⟨Nat.find existsHit,by omega,bt,(all _ ub bt).2.1 hit,?_⟩
      intro j aj jb eq
      have reach : X w s h j = X w s h u + 2 := by
        rw [← hit]
        exact congrArg (coord (Parity.turnLeft h)) eq
      by_cases ju : j < u
      · have := prior j aj ju
        omega
      · exact Nat.find_min existsHit jb ⟨by omega,by omega,reach⟩

theorem runs_force_plateaux (both : Mixed w) (valid : Valid w s) (paint : Painted s)
    (runs : ∀ n N : ℕ, ∃ a ≥ N, ∃ b, Run w s a n b) : LongPlateaux w s := by
  apply stale_passages both valid paint
  intro D N
  obtain ⟨a,ha,b,r⟩ := runs (D+1) N
  obtain ⟨u,hu,_,nz,first⟩ := (bound r).2.2.2 (by omega)
  exact ⟨a,ha,u,by omega,nz,first⟩

#print axioms runs_force_plateaux
end TurmiteLean.Highways.Velocity.Sweeps
