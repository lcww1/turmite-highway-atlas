import TurmiteLean.CarrierLift

/-! The first read beyond the forced prefix. All times are physical.
This checker carries departure counts as affine functions of n-7. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeTurn

def count (w : Word) (p : Cell) : Nat → Nat
  | 0 => 0
  | i+1 => count w p i + if p = (orbit w i).cell then 1 else 0

theorem symbol (w : Word) (p : Cell) (i : Nat) :
    (orbit w i).symbols p = count w p i % w.turns.length := by
  induction i with
  | zero => simp [blank,orbit,count]
  | succ i ih =>
    rw [orbit,count]
    by_cases e : p = (orbit w i).cell
    · have o : (orbit w i).read = count w p i % w.turns.length := by
        rw [State.read,← e,ih]
      simp [step,o,e,Nat.mod_add_mod]
    · simp [step,e,ih]

def limit (m : Nat) := 6*(m+2)-3

structure At (w : Word) (m i : Nat) (p : Cell) (h : Side) (g : Tape) : Prop where
  position : (orbit w i).cell = p
  dir : (orbit w i).heading = h
  history : ∀ z, count w z i = g z
  earlier : ∀ j < i, count w (orbit w j).cell j < limit m

variable {w : Word} {m i : Nat} {p : Cell} {h : Side} {g : Tape}

def needed (m j : Nat) := if j%(m+2) = m then Rotor.right else Rotor.left

theorem At.move (s : At w m i p h g) (c : Lift.Compatible m w) (room : g p < limit m)
    {r : Rotor} (turn : needed m (g p) = r) :
    let e := Parity.turn r h
    At w m (i+1) (neighbour p e) e (put g p (g p+1)) := by
  have a := c (g p) room
  rw [turn_rule] at a
  have b : w.turns[(orbit w i).read]?.getD .left = r := by
    rw [State.read,s.position,symbol,s.history,a]
    exact turn
  refine ⟨?_,?_,?_,?_⟩
  · simp only [orbit,step,b,s.position,s.dir]
  · simp only [orbit,step,b,s.dir]
  · intro z
    simp only [count,s.position,s.history,put]
    split <;> simp_all
  · intro j hj
    by_cases e : j=i
    · subst j; rw [s.position,s.history];exact room
    · exact s.earlier j (by omega)

local notation "L" => Parity.turnLeft
def p1 (p : Cell) (h : Side) := neighbour p (L h)
def p2 (p : Cell) (h : Side) := neighbour (p1 p h) (L (L h))
def p3 (p : Cell) (h : Side) := neighbour (p2 p h) (L (L (L h)))

def addFour (g : Tape) (a b c d : Cell) (j : Nat) : Tape :=
  fun p => if p = a ∨ p = b ∨ p = c ∨ p = d then g p + j else g p

def room (m x q : Nat) := ∀ j < q, x+j < limit m ∧ needed m (x+j) = .left

theorem distinct (p : Cell) (h : Side) :
    let b := p1 p h
    let c := p2 p h
    let d := p3 p h
    p ≠ b ∧ p ≠ c ∧ p ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ neighbour d h = p := by
  rcases p with ⟨x,y⟩
  cases h <;> simp [p1,p2,p3,neighbour,Parity.turnLeft] <;> omega

theorem At.squares (s : At w m i p h g) (compatible : Lift.Compatible m w) (q : Nat)
    (ra : room m (g p) q) (rb : room m (g (p1 p h)) q)
    (rc : room m (g (p2 p h)) q) (rd : room m (g (p3 p h)) q) :
    At w m (i+4*q) p h (addFour g p (p1 p h) (p2 p h) (p3 p h) q) := by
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
    have last {x : Nat} (a : room m x (q+1)) := a q (Nat.lt_succ_self _)
    have prev {x : Nat} (a : room m x (q+1)) : room m x q := fun j hj => a j (by omega)
    have a := ih (prev ra) (prev rb) (prev rc) (prev rd)
    let f := addFour g p b c d q
    change At w m (i+4*q) p h f at a
    let g₁ := put f p (f p+1)
    let g₂ := put g₁ b (g₁ b+1)
    let g₃ := put g₂ c (g₂ c+1)
    have a0 : f p = g p + q := by simp [f,addFour]
    have a1 : g₁ b = g b + q := by simp [g₁,put,f,addFour,b,Ne.symm ab]
    have a2 : g₂ c = g c + q := by simp [g₂,g₁,put,f,addFour,b,c,Ne.symm ac,Ne.symm bc]
    have a3 : g₃ d = g d + q := by simp [g₃,g₂,g₁,put,f,addFour,b,c,d,Ne.symm ad,Ne.symm bd,Ne.symm cd]
    have s1 : At w m (i+4*q+1) b (L h) g₁ :=
      a.move compatible (a0.symm ▸ (last ra).1) (r:=.left) (a0.symm ▸ (last ra).2)
    have s2 : At w m (i+4*q+2) c (L (L h)) g₂ :=
      s1.move compatible (a1.symm ▸ (last rb).1) (r:=.left) (a1.symm ▸ (last rb).2)
    have s3 : At w m (i+4*q+3) d (L (L (L h))) g₃ :=
      s2.move compatible (a2.symm ▸ (last rc).1) (r:=.left) (a2.symm ▸ (last rc).2)
    have s4 : At w m (i+4*q+4) (neighbour d (L (L (L (L h))))) (L (L (L (L h)))) (put g₃ d (g₃ d+1)) :=
      s3.move compatible (a3.symm ▸ (last rd).1) (r:=.left) (a3.symm ▸ (last rd).2)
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

abbrev Line := TurmiteLean.Highways.SingleRight.Compression.Line
def plus (x y : Line) : Line := ⟨x.base+y.base,x.slope+y.slope⟩
def times (j : Nat) (x : Line) : Line := ⟨j*x.base,j*x.slope⟩
def const (b : Nat) : Line := ⟨b,0⟩
def fits (x y : Line) : Bool := decide (x.base ≤ y.base ∧ x.slope ≤ y.slope)

theorem below {x y : Line} (h : fits x y = true) (k : Nat) : x.atK k ≤ y.atK k :=
  by
    simp only [fits,decide_eq_true_eq] at h
    exact Compression.Line.le h k

theorem val (x y : Line) (k : Nat) : (plus x y).atK k = x.atK k + y.atK k := by
  simp [plus,Compression.Line.atK,Nat.add_mul];omega
theorem mul (j : Nat) (x : Line) (k : Nat) : (times j x).atK k = j * x.atK k := by
  simp [times,Compression.Line.atK,Nat.mul_add,Nat.mul_assoc]

/-- For j completed R colours at the site, a left stretch ends before
the next R. The second upper bound prevents consulting the free suffix. -/
def leftOK (n a q : Line) (j : Nat) : Bool :=
  fits (times j n) (a.tick) &&
  fits (plus a q).tick.tick (times (j+1) n) &&
  fits (plus a q).tick.tick.tick (times 6 n)

def rightOK (n a : Line) (j : Nat) : Bool :=
  decide (a.tick.tick = times (j+1) n) && fits a.tick.tick.tick.tick (times 6 n)

variable {n a q : Line} {k j : Nat}

theorem left_sound (len : n.atK k = m+2) (e : leftOK n a q j = true) :
    room m (a.atK k) (q.atK k) := by
  simp only [leftOK,Bool.and_eq_true] at e
  have u := below e.1.1 k
  have v := below e.1.2 k
  have b := below e.2 k
  simp only [mul,len,Compression.Line.tick_eq,val,Nat.succ_mul] at u v b
  intro i hi
  refine ⟨by unfold limit;omega,?_⟩
  unfold needed
  have ne : (a.atK k+i)%(m+2) ≠ m := by
    by_cases c : a.atK k+i < j*(m+2)
    · have eq : a.atK k+i+1=j*(m+2) := by omega
      have z := congrArg (· % (m+2)) eq
      rw [Nat.mul_mod_left] at z
      intro same
      rw [← Nat.mod_add_mod,same,Nat.mod_eq_of_lt (show m+1<m+2 by omega)] at z
      omega
    · let r := a.atK k+i-j*(m+2)
      have low : r<m := by unfold r;omega
      have eq : a.atK k+i = r+j*(m+2) := by unfold r;omega
      rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : r < m+2)]
      omega
  simp [ne]

theorem right_sound (len : n.atK k = m+2) (e : rightOK n a j = true) :
    a.atK k < limit m ∧ needed m (a.atK k) = .right := by
  simp only [rightOK,Bool.and_eq_true,decide_eq_true_eq] at e
  have u := congrArg (fun x : Line => x.atK k) e.1
  have b := below e.2 k
  simp only [mul,len,Compression.Line.tick_eq,Nat.succ_mul] at u b
  refine ⟨by unfold limit;omega,?_⟩
  have eq : a.atK k = m+j*(m+2) := by omega
  simp [needed,eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : m < m+2)]

structure Board where
  head : Cell
  dir : Side
  time : Line
  visits : Cell → Line

def init : Board := ⟨(0,0),.north,const 0,fun _ => const 0⟩

def Real (w : Word) (m k : Nat) (b : Board) :=
  At w m (b.time.atK k) b.head b.dir (fun p => (b.visits p).atK k)

inductive Op where
  | left (j : Nat)
  | right (j : Nat)
  | squares (q : Line) (a b c d : Nat)

def valid (n : Line) (s : Board) : Op → Bool
  | .left j => leftOK n (s.visits s.head) (const 1) j
  | .right j => rightOK n (s.visits s.head) j
  | .squares q a b c d =>
    leftOK n (s.visits s.head) q a &&
    leftOK n (s.visits (p1 s.head s.dir)) q b &&
    leftOK n (s.visits (p2 s.head s.dir)) q c &&
    leftOK n (s.visits (p3 s.head s.dir)) q d

def move (s : Board) (r : Rotor) : Board :=
  let e := Parity.turn r s.dir
  ⟨neighbour s.head e,e,s.time.tick,fun x =>
    if x = s.head then (s.visits s.head).tick else s.visits x⟩

def next (s : Board) : Op → Board
  | .left _ => move s .left
  | .right _ => move s .right
  | .squares q _ _ _ _ =>
    let p := s.head
    let h := s.dir
    ⟨p,h,s.time.addLaps q,fun x =>
      if x=p ∨ x=p1 p h ∨ x=p2 p h ∨ x=p3 p h then plus (s.visits x) q else s.visits x⟩

variable {s : Board}

theorem real_move (a : Real w m k s) (c : Lift.Compatible m w) (r : Rotor)
    (l : (s.visits s.head).atK k < limit m)
    (u : needed m ((s.visits s.head).atK k) = r) : Real w m k (move s r) := by
  unfold Real at a
  have h := a.move c l u
  have xs : (fun x => (if x = s.head then (s.visits s.head).tick else s.visits x).atK k) =
      put (fun p => (s.visits p).atK k) s.head ((s.visits s.head).atK k+1) := by
    funext x; unfold put; split <;> simp [Compression.Line.tick_eq]
  simp only [Real,move,Compression.Line.tick_eq,xs]
  exact h

theorem real_next (a : Real w m k s) (c : Lift.Compatible m w) (len : n.atK k = m+2)
    (op : Op) (h : valid n s op = true) : Real w m k (next s op) := by
  cases op with
  | left j =>
    have l := left_sound (a:=s.visits s.head) (q:=const 1) (j:=j) len h 0 (by
      simp [const,Compression.Line.atK])
    simp only [Nat.add_zero] at l
    exact real_move a c .left l.1 l.2
  | right j =>
    have r := right_sound (a:=s.visits s.head) (j:=j) len h
    exact real_move a c .right r.1 r.2
  | squares q i j u v =>
    simp only [valid,Bool.and_eq_true] at h
    unfold Real at a
    have b := a.squares c (q.atK k) (left_sound len h.1.1.1)
      (left_sound len h.1.1.2) (left_sound len h.1.2) (left_sound len h.2)
    have e : (fun p => ((next s (.squares q i j u v)).visits p).atK k) =
        addFour (fun p => (s.visits p).atK k) s.head (p1 s.head s.dir)
          (p2 s.head s.dir) (p3 s.head s.dir) (q.atK k) := by
      funext p; simp only [next,addFour];split <;> simp [val]
    unfold Real
    rw [e]
    simp only [next,Compression.Line.laps_eq]
    exact b

def execute (n : Line) (s : Board) : List Op → Option Board
  | [] => some s
  | x::xs => if valid n s x then execute n (next s x) xs else none

theorem accepted (c : Lift.Compatible m w) (len : n.atK k = m+2)
    {xs : List Op} {z : Board} (a : Real w m k s) (h : execute n s xs = some z) :
    Real w m k z := by
  induction xs generalizing s with
  | nil => simp [execute] at h; subst s;exact a
  | cons x xs ih =>
    rw [execute] at h
    split at h
    · exact ih (real_next a c len x (by assumption)) h
    · contradiction

def check (n : Line) (xs : List Op) (t : Line) (p : Cell) (h : Side) : Bool :=
  match execute n init xs with
  | none => false
  | some s => decide (s.head = p ∧ s.dir = h ∧ s.time = t ∧
      (s.visits s.head).tick.tick.tick = times 6 n)

def First (w : Word) (m t : Nat) (p : Cell) (h : Side) : Prop :=
  (∀ j < t, count w (orbit w j).cell j < limit m) ∧
  (orbit w t).cell = p ∧ (orbit w t).heading = h ∧ count w p t = limit m ∧
  (orbit w t).read = limit m % w.turns.length

theorem conclusion (c : Lift.Compatible m w) (len : n.atK k = m+2)
    {xs : List Op} {t : Line} (e : check n xs t p h = true) : First w m (t.atK k) p h := by
  unfold check at e
  cases a : execute n init xs with
  | none => simp [a] at e
  | some z =>
    simp only [a,decide_eq_true_eq] at e
    obtain ⟨rfl,rfl,rfl,q⟩ := e
    have init_ok : Real w m k init := by
      simp only [Real,init,const,Compression.Line.atK,Nat.zero_mul,Nat.add_zero]
      exact ⟨rfl,rfl,fun _ => rfl,fun j h => by omega⟩
    have b := accepted c len init_ok a
    have d := congrArg (fun v : Line => v.atK k) q
    simp only [Compression.Line.tick_eq,mul,len] at d
    have g : count w z.head (z.time.atK k) = limit m := by
      rw [b.history]
      unfold limit
      omega
    exact ⟨b.earlier,b.position,b.dir,g,by rw [State.read,b.position,symbol,g]⟩

end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeTurn
