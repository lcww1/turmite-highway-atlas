import TurmiteLean.Reachability

/-! Any finite list of free ranks. Every entry is checked against the same cyclic word. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
open FreeTurn (symbol limit needed room p1 p2 p3 addFour distinct
  Line plus times const val mul leftOK rightOK left_sound right_sound Board init)
variable {n : Line} {k : Nat}

structure At (B : Nat) (w : Word) (m i : Nat) (p : Cell) (h : Side) (g : Tape) : Prop where
  position : (orbit w i).cell = p
  dir : (orbit w i).heading = h
  history : ∀ z, FreeTurn.count w z i = g z
  earlier : ∀ j < i, FreeTurn.count w (orbit w j).cell j < limit m+B

variable {B : Nat} {w : Word} {m i : Nat} {p : Cell} {h : Side} {g : Tape}

theorem At.move (s : At B w m i p h g) (c : Lift.Compatible m w) (room : g p < limit m)
    {r : Rotor} (turn : needed m (g p) = r) :
    let e := Parity.turn r h
    At B w m (i+1) (neighbour p e) e (put g p (g p+1)) := by
  have a := c (g p) room
  rw [turn_rule] at a
  have b : w.turns[(orbit w i).read]?.getD .left = r := by
    rw [State.read,s.position,symbol,s.history,a]
    exact turn
  refine ⟨?_,?_,?_,?_⟩
  · simp only [orbit,step,b,s.position,s.dir]
  · simp only [orbit,step,b,s.dir]
  · intro z
    simp only [FreeTurn.count,s.position,s.history,put]
    split <;> simp_all
  · intro j hj
    by_cases e : j=i
    · subst j; rw [s.position,s.history];omega
    · exact s.earlier j (by omega)

theorem At.fresh {j : Nat} (s : At B w m i p h g) (hj : j < B) (room : g p = limit m+j)
    {r : Rotor} (turn : Reachability.letter w (limit m+j) = r) :
    let e := Parity.turn r h
    At B w m (i+1) (neighbour p e) e (put g p (g p+1)) := by
  have b : w.turns[(orbit w i).read]?.getD .left = r := by
    rw [State.read,s.position,symbol,s.history,room]
    exact turn
  refine ⟨?_,?_,?_,?_⟩
  · simp only [orbit,step,b,s.position,s.dir]
  · simp only [orbit,step,b,s.dir]
  · intro z
    simp only [FreeTurn.count,s.position,s.history,put]
    split <;> simp_all
  · intro j hj
    by_cases e : j=i
    · subst j; rw [s.position,s.history];omega
    · exact s.earlier j (by omega)

local notation "L" => Parity.turnLeft

theorem At.squares (s : At B w m i p h g) (compatible : Lift.Compatible m w) (q : Nat)
    (ra : room m (g p) q) (rb : room m (g (p1 p h)) q)
    (rc : room m (g (p2 p h)) q) (rd : room m (g (p3 p h)) q) :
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
    have last {x : Nat} (a : room m x (q+1)) := a q (Nat.lt_succ_self _)
    have prev {x : Nat} (a : room m x (q+1)) : room m x q := fun j hj => a j (by omega)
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
      a.move compatible (a0.symm ▸ (last ra).1) (r:=.left) (a0.symm ▸ (last ra).2)
    have s2 : At B w m (i+4*q+2) c (L (L h)) g₂ :=
      s1.move compatible (a1.symm ▸ (last rb).1) (r:=.left) (a1.symm ▸ (last rb).2)
    have s3 : At B w m (i+4*q+3) d (L (L (L h))) g₃ :=
      s2.move compatible (a2.symm ▸ (last rc).1) (r:=.left) (a2.symm ▸ (last rc).2)
    have s4 : At B w m (i+4*q+4) (neighbour d (L (L (L (L h))))) (L (L (L (L h)))) (put g₃ d (g₃ d+1)) :=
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

def Real (B : Nat) (w : Word) (m k : Nat) (b : Board) :=
  At B w m (b.time.atK k) b.head b.dir (fun p => (b.visits p).atK k)

inductive Op where
  | fresh (j : Nat) (r : Rotor)
  | left (j : Nat)
  | right (j : Nat)
  | squares (q : Line) (a b c d : Nat)

def valid (f : List Rotor) (n : Line) (s : Board) : Op → Bool
  | .fresh j r => decide ((j < f.length ∧ f[j]?.getD .left = r) ∧
      (s.visits s.head).tick.tick.tick = plus (times 6 n) (const j))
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
  | .fresh _ r => move s r
  | .left _ => move s .left
  | .right _ => move s .right
  | .squares q _ _ _ _ =>
    let p := s.head
    let h := s.dir
    ⟨p,h,s.time.addLaps q,fun x =>
      if x=p ∨ x=p1 p h ∨ x=p2 p h ∨ x=p3 p h then plus (s.visits x) q else s.visits x⟩

variable {s : Board}

theorem real_move (a : Real B w m k s) (c : Lift.Compatible m w) (r : Rotor)
    (l : (s.visits s.head).atK k < limit m)
    (u : needed m ((s.visits s.head).atK k) = r) : Real B w m k (move s r) := by
  unfold Real at a
  have h := a.move c l u
  have xs : (fun x => (if x = s.head then (s.visits s.head).tick else s.visits x).atK k) =
      put (fun p => (s.visits p).atK k) s.head ((s.visits s.head).atK k+1) := by
    funext x; unfold put; split <;> simp [Compression.Line.tick_eq]
  simp only [Real,move,Compression.Line.tick_eq,xs]
  exact h

theorem real_next {f : List Rotor} (free : ∀ j < f.length, Reachability.letter w (limit m+j) = f[j]?.getD .left) (a : Real f.length w m k s) (c : Lift.Compatible m w) (len : n.atK k = m+2)
    (op : Op) (h : valid f n s op = true) : Real f.length w m k (next s op) := by
  cases op with
  | fresh j r =>
    simp only [valid,decide_eq_true_eq] at h
    have x := congrArg (fun z : Line => z.atK k) h.2
    simp only [Compression.Line.tick_eq,val,mul,len,show ∀ v, (const v).atK k = v by simp [const,Compression.Line.atK]] at x
    unfold Real at a
    have eq : (s.visits s.head).atK k = limit m+j := by unfold limit;omega
    have u := a.fresh h.1.1 eq (r:=r) ((free j h.1.1).trans h.1.2)
    have xs : (fun x => (if x = s.head then (s.visits s.head).tick else s.visits x).atK k) =
        put (fun p => (s.visits p).atK k) s.head ((s.visits s.head).atK k+1) := by
      funext x; unfold put; split <;> simp [Compression.Line.tick_eq]
    simp only [Real,next,move,Compression.Line.tick_eq,xs]
    exact u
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

def execute (f : List Rotor) (n : Line) (s : Board) : List Op → Option Board
  | [] => some s
  | x::xs => if valid f n s x then execute f n (next s x) xs else none

theorem accepted {f : List Rotor} (free : ∀ j < f.length, Reachability.letter w (limit m+j) = f[j]?.getD .left) (c : Lift.Compatible m w) (len : n.atK k = m+2)
    {xs : List Op} {z : Board} (a : Real f.length w m k s) (h : execute f n s xs = some z) :
    Real f.length w m k z := by
  induction xs generalizing s with
  | nil => simp [execute] at h; subst s;exact a
  | cons x xs ih =>
    rw [execute] at h
    split at h
    · exact ih (real_next free a c len x (by assumption)) h
    · contradiction

def check (f : List Rotor) (n : Line) (xs : List Op) (t : Line) (p : Cell) (h : Side) : Bool :=
  match execute f n init xs with
  | none => false
  | some s => decide (s.head = p ∧ s.dir = h ∧ s.time = t ∧
      (s.visits s.head).tick.tick.tick = plus (times 6 n) (const f.length))

def First (f : List Rotor) (w : Word) (m t : Nat) (p : Cell) (h : Side) : Prop :=
  (∀ j < t, FreeTurn.count w (orbit w j).cell j < limit m+f.length) ∧
  (orbit w t).cell = p ∧ (orbit w t).heading = h ∧ FreeTurn.count w p t = limit m+f.length ∧
  (orbit w t).read = (limit m+f.length) % w.turns.length

theorem conclusion {f : List Rotor} (free : ∀ j < f.length, Reachability.letter w (limit m+j) = f[j]?.getD .left) (c : Lift.Compatible m w) (len : n.atK k = m+2)
    {xs : List Op} {t : Line} (e : check f n xs t p h = true) : First f w m (t.atK k) p h := by
  unfold check at e
  cases a : execute f n init xs with
  | none => simp [a] at e
  | some z =>
    simp only [a,decide_eq_true_eq] at e
    obtain ⟨rfl,rfl,rfl,q⟩ := e
    have init_ok : Real f.length w m k init := by
      simp only [Real,init,const,Compression.Line.atK,Nat.zero_mul,Nat.add_zero]
      exact ⟨rfl,rfl,fun _ => rfl,fun j h => by omega⟩
    have b := accepted free c len init_ok a
    have d := congrArg (fun v : Line => v.atK k) q
    simp only [Compression.Line.tick_eq,val,mul,len,show ∀ v, (const v).atK k = v by simp [const,Compression.Line.atK]] at d
    have g : FreeTurn.count w z.head (z.time.atK k) = limit m+f.length := by
      rw [b.history]
      unfold limit
      omega
    exact ⟨b.earlier,b.position,b.dir,g,by rw [State.read,b.position,symbol,g]⟩

#print axioms conclusion
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
