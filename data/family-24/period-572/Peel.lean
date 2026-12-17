import TurmiteLean.Reachability

/-! Reverse a known stretch of the final approach.
The local history gives counts before any reduction modulo the rule.
Every equivalence includes the absolute blank clock and the same frame. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Lift FreeTurn Reachability
variable {m k l T : Nat} {w : Word} {F : Frame} {p q z : Pose} {f g u : Tape}

structure Site (w : Word) (F : Frame) (T : Nat) (p : Pose) (g : Tape) : Prop where
  cell : (orbit w T).cell = F.place p.1
  face : (orbit w T).heading = F.dir p.2
  visits : ∀ x, zone x → FreeTurn.count w (F.place x) T = g x

def Pull (m : Nat) (q : Pose) (g : Tape) (p : Pose) (f : Tape) (k : Nat) : Prop :=
  ∀ (w : Word) (F : Frame) (T : Nat), Compatible m w →
    (Site w F T q g ↔ ∃ U, T = U+k ∧ Site w F U p f) ∧
    (Site w F T q g → ∀ i < T, T ≤ i+k → FreeTurn.count w (orbit w i).cell i < limit m)

theorem refl (m : Nat) (p : Pose) (g : Tape) : Pull m p g p g 0 := by
  intro w F T _
  constructor
  · simp
  · intro _ i hi he;omega

theorem join (a : Pull m q g p f k) (b : Pull m p f z u l) : Pull m q g z u (k+l) := by
  intro w F T c
  constructor
  · rw [(a w F T c).1]
    constructor
    · rintro ⟨i,hi,g⟩
      obtain ⟨j,hj,h⟩ := (b w F i c).1.mp g
      exact ⟨j,by omega,h⟩
    · rintro ⟨i,hi,g⟩
      exact ⟨i+l,by omega,(b w F _ c).1.mpr ⟨i,rfl,g⟩⟩
  · intro e i hi hl
    obtain ⟨U,hu,v⟩ := (a w F T c).1.mp e
    by_cases j : i < U
    · exact (b w F U c).2 v i j (by omega)
    · exact (a w F T c).2 e i hi (by omega)

def erase (g : Tape) (x : Cell) (n : Nat) : Tape := fun y => if y=x then g y-n else g y

def room (m : Nat) (r : Rotor) (a : Nat) : Prop :=
  0 < a ∧ a-1 < limit m ∧ needed m (a-1) = r

def forward (p : Pose) (r : Rotor) : Pose :=
  (neighbour p.1 (Parity.turn r p.2),Parity.turn r p.2)

theorem turn_inj (r : Rotor) (a b : Side) (e : Parity.turn r a = Parity.turn r b) : a=b := by
  cases r <;> cases a <;> cases b <;> first | rfl | contradiction

theorem loc_inj (h : Side) (a b : Cell) (e : neighbour a h = neighbour b h) : a=b := by
  cases h <;> simp [neighbour,Prod.ext_iff] at * <;> omega

theorem one (p : Pose) (g : Tape) (r : Rotor) (z : zone p.1)
    (a : room m r (g p.1)) :
    Pull m (forward p r) g p (erase g p.1 1) 1 := by
  intro w F T c
  obtain ⟨pos,h,t⟩ := a
  have e := c _ h
  rw [turn_rule] at e
  have read (j : Nat) (v : FreeTurn.count w (orbit w j).cell j = g p.1-1) :
      w.turns[(orbit w j).read]?.getD .left = r := by
    rw [State.read,symbol,v,e]
    exact t
  have iff : Site w F T (forward p r) g ↔ ∃ U, T=U+1 ∧ Site w F U p (erase g p.1 1) := by
    constructor
    · intro s
      cases T with
      | zero =>
        have l := s.visits _ z
        rw [FreeTurn.count] at l
        omega
      | succ j =>
        have h := s.face
        have x := s.cell
        change Parity.turn (w.turns[(orbit w j).read]?.getD .left) (orbit w j).heading =
          F.dir (Parity.turn r p.2) at h
        change neighbour (orbit w j).cell (Parity.turn (w.turns[(orbit w j).read]?.getD .left)
          (orbit w j).heading) = F.place (neighbour p.1 (Parity.turn r p.2)) at x
        rw [h,← F.move] at x
        have y := loc_inj _ _ _ x
        have v := s.visits _ z
        rw [FreeTurn.count,y,ite_eq_left rfl] at v
        have rj := read j (by rw [y];omega)
        rw [rj,← F.turn] at h
        refine ⟨j,rfl,y,turn_inj _ _ _ h,?_⟩
        intro b hb
        have l := s.visits b hb
        simp only [FreeTurn.count,y,F.inj] at l
        unfold erase
        split at l <;> split <;> first | omega | contradiction
    · rintro ⟨j,rfl,s⟩
      have v := s.visits _ z
      simp only [erase] at v
      have u := read j (by rw [s.cell];exact v)
      refine ⟨?_,?_,?_⟩
      · simp only [orbit,step,forward,u,s.cell,s.face,F.turn,F.move]
      · simp only [orbit,step,forward,u,s.face,F.turn]
      · intro b hb
        simp only [FreeTurn.count,s.cell,F.inj,s.visits b hb,erase]
        split
        · next he => subst b; omega
        · omega

  refine ⟨iff,?_⟩
  intro s i hi lo
  obtain ⟨U,hu,e⟩ := iff.mp s
  have eq : i=U := by omega
  subst i
  rw [e.cell,e.visits _ z]
  simpa [erase] using h

def four (g : Tape) (a b c d : Cell) (k : Nat) : Tape :=
  fun y => if y=a ∨ y=b ∨ y=c ∨ y=d then g y-k else g y

def lapsOK (m : Nat) (g : Tape) (k : Nat) (a : Cell) : Prop :=
  zone a ∧ ∀ i < k, room m .left (g a-i)

theorem loops {a b c d : Pose} (e : forward a .left = b) (e' : forward b .left = c)
    (e'' : forward c .left = d) (e''' : forward d .left = a)
    (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (ad : a.1 ≠ d.1)
    (bc : b.1 ≠ c.1) (bd : b.1 ≠ d.1) (cd : c.1 ≠ d.1)
    (g : Tape) (k : Nat)
    (a1 : lapsOK m g k a.1) (b1 : lapsOK m g k b.1)
    (c1 : lapsOK m g k c.1) (d1 : lapsOK m g k d.1) :
    Pull m a g a (four g a.1 b.1 c.1 d.1 k) (4*k) := by
  induction k with
  | zero =>
    have same : four g a.1 b.1 c.1 d.1 0 = g := by funext j;simp [four]
    rw [same,Nat.mul_zero]
    exact refl _ _ _
  | succ i ih =>
    let f := four g a.1 b.1 c.1 d.1 i
    have h := ih ⟨a1.1,fun j hj => a1.2 j (by omega)⟩ ⟨b1.1,fun j hj => b1.2 j (by omega)⟩
      ⟨c1.1,fun j hj => c1.2 j (by omega)⟩ ⟨d1.1,fun j hj => d1.2 j (by omega)⟩
    have s := one (m:=m) d f .left d1.1 (by simpa [f,four] using d1.2 i (by omega))
    have t := one (m:=m) c (erase f d.1 1) .left c1.1
      (by simpa [f,four,erase,cd] using c1.2 i (by omega))
    have u := one (m:=m) b (erase (erase f d.1 1) c.1 1) .left b1.1
      (by simpa [f,four,erase,bc,bd] using b1.2 i (by omega))
    have v := one (m:=m) a (erase (erase (erase f d.1 1) c.1 1) b.1 1) .left a1.1
      (by simpa [f,four,erase,ab,ac,ad] using a1.2 i (by omega))
    rw [e'''] at s
    rw [e''] at t
    rw [e'] at u
    rw [e] at v
    have done := join (join (join (join h s) t) u) v
    have eq : erase (erase (erase (erase f d.1 1) c.1 1) b.1 1) a.1 1 =
        four g a.1 b.1 c.1 d.1 (i+1) := by
      funext p
      simp only [erase,f,four]
      grind
    rw [eq] at done
    rw [Nat.mul_succ]
    exact done

theorem left {m j : Nat} (i : Nat) (a : 0 < j) (b : j ≤ limit m)
    (c : i*(m+2) < j) (d : j ≤ i*(m+2)+(m+2)) (e : j ≠ i*(m+2)+m+1) :
    room m .left j := by
  refine ⟨a,by omega,?_⟩
  have eq : j-1 = (j-1-i*(m+2))+i*(m+2) := by omega
  unfold needed
  rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]

theorem right {m j : Nat} (i : Nat) (a : j ≤ limit m) (b : j = i*(m+2)+m+1) :
    room m .right j := by
  refine ⟨by omega,by omega,?_⟩
  unfold needed
  rw [b,Nat.add_sub_cancel,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega),ite_eq_left rfl]

theorem avoid {m j : Nat} (a : 0 < j) (b : j ≤ limit m)
    (c : j ≠ m+1 ∧ j ≠ 2*m+3 ∧ j ≠ 3*m+5 ∧ j ≠ 4*m+7 ∧ j ≠ 5*m+9) :
    room m .left j := by
  have e : j ≤ 6*m+9 := by unfold limit at b;omega
  by_cases h : j ≤ m+2
  · apply left 0 <;> omega
  by_cases k : j ≤ 2*(m+2)
  · apply left 1 <;> omega
  by_cases l : j ≤ 3*(m+2)
  · apply left 2 <;> omega
  by_cases u : j ≤ 4*(m+2)
  · apply left 3 <;> omega
  by_cases v : j ≤ 5*(m+2)
  · apply left 4 <;> omega
  apply left 5 <;> omega

#print axioms one
#print axioms loops
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
