import TurmiteLean.CarrierMachine

/-! Correctness of the packed literal-colour replay. The table is checked
against the word, including the wrap from the last colour to the first. -/
namespace TurmiteLean.Highways.SingleRight.KernelMachine.Carrier

local notation "L" => Parity.turnLeft
variable {w : Word} {n t o : Nat} {z : Grid} {v : Four} {h : Side} {f : Tape}

structure Law (w : Word) (n t : Nat) : Prop where
  len : w.turns.length = n
  size : n ≤ 4096
  atCell : ∀ c < n, w.turns[c]?.getD .left = if digit t c = 0 then .right else .left
  countdown : ∀ c < n, 0 < digit t c → digit t ((c+1)%n) + 1 = digit t c

theorem Law.pos (l : Law w n t) : 0 < n := l.len ▸ List.length_pos_iff.mpr w.nonempty

theorem Law.wait (l : Law w n t) {c j : Nat} (hc : c < n) (hj : j ≤ digit t c) :
    w.turns[(c+j)%n]?.getD .left = if j = digit t c then .right else .left := by
  have aux (i : Nat) (hi : i ≤ digit t c) : digit t ((c+i)%n) + i = digit t c := by
    induction i with
    | zero => simp [Nat.mod_eq_of_lt hc]
    | succ i ih =>
      have eq := ih (by omega)
      have a := l.countdown _ (Nat.mod_lt (c+i) l.pos) (by omega)
      rw [Nat.mod_add_mod] at a
      rw [Nat.add_assoc] at a
      omega
  rw [l.atCell _ (Nat.mod_lt _ l.pos)]
  have := aux j hj
  split <;> split <;> first | rfl | omega

def state (o : Nat) (z : Grid) : State := ⟨corner z o z.h,z.h,dist 0 o z⟩
def Good (w : Word) (o : Nat) (z : Grid) := orbit w z.clock = state o z

theorem start_good (w : Word) (o : Nat) : Good w o (start o) := by
  have rows (j : Int) : row (start o) j = 0 := by simp [row,start,stack]
  have zero (j : Nat) : read 0 0 j = 0 := by
    change ((0 >>> (12*j)) % 4096) ^^^ 0 = 0
    simp [Nat.shiftRight_eq_div_pow]
  have e : dist 0 o (start o) = fun _ => 0 := by
    funext p; simp [dist,rows,zero]
  unfold Good state
  rw [e]
  simp [start,orbit,blank,corner]

structure Around (o : Nat) (z : Grid) (v : Four) (f : Tape) : Prop where
  a : f (corner z o z.h) = v.a
  b : f (corner z o (L z.h)) = v.b
  c : f (corner z o (L (L z.h))) = v.c
  d : f (corner z o (L (L (L z.h)))) = v.d
  rest : ∀ p, (∀ e, p ≠ corner z o e) → f p = dist 0 o z p

theorem Around.unique {g : Tape} (a : Around o z v f) (b : Around o z v g) : f = g := by
  funext p
  by_cases h : ∀ e, p ≠ corner z o e
  · exact (a.rest p h).trans (b.rest p h).symm
  obtain ⟨e,eq⟩ := Classical.not_forall.mp h
  have eq' := Classical.not_not.mp eq
  subst p
  have aa := a.a.trans b.a.symm
  have bb := a.b.trans b.b.symm
  have cc := a.c.trans b.c.symm
  have dd := a.d.trans b.d.symm
  cases hh : z.h <;> rw [hh] at aa bb cc dd <;> cases e <;>
    first | exact aa | exact bb | exact cc | exact dd

/- The next two row lemmas adapt PackedRows and GridSound at the pinned
   revision. The encoding mask is zero independently of the colour bound. -/

private theorem unorderBound (h : Side) (b : v.bound 4094) :
    (unorder h v).bound 4094 := by
  cases h <;> simp only [Four.bound,unorder] at * <;> omega

variable {r : Result}

theorem placed0 (z : Grid) (b : r.vals.bound 4094) :
    order z.h (corners 0 (place 0 z r)) = r.vals := by
  let w := unorder z.h r.vals
  obtain ⟨wa,wb,wc,wd⟩ := unorderBound z.h b
  have hit : corners 0 (place 0 z r) = w := by
    change w.a ≤ 4094+1 at wa
    change w.b ≤ 4094+1 at wb
    change w.c ≤ 4094+1 at wc
    change w.d ≤ 4094+1 at wd
    change Four.mk (read 0 (write 0 z.high z.x w.b w.a) (z.x+1))
      (read 0 (write 0 z.high z.x w.b w.a) z.x)
      (read 0 (write 0 z.low z.x w.c w.d) z.x)
      (read 0 (write 0 z.low z.x w.c w.d) (z.x+1)) = w
    simp only [read_write _ _ _ w.b w.a _ (by omega : 0 < 4096) (by omega) (by omega),
      read_write _ _ _ w.c w.d _ (by omega : 0 < 4096) (by omega) (by omega),
      Nat.succ_ne_self,↓reduceIte]
  rw [hit]
  unfold w
  cases z.h <;> rfl

theorem untouched0 (b : r.vals.bound 4094) (p : Cell)
    (away : ∀ e, p ≠ corner z o e) :
    dist 0 o (place 0 z r) p = dist 0 o z p := by
  rcases p with ⟨x,y⟩
  have ne := away .north
  have nw := away .west
  have se := away .east
  have sw := away .south
  simp only [corner, Ne,Prod.mk.injEq] at ne nw se sw
  obtain ⟨wa,wb,wc,wd⟩ := unorderBound z.h b
  by_cases hx : x + (o : Int) + 1 < 0
  · simp [dist,hx]
  by_cases hy : y-z.y = 0
  · simp only [dist,place,hx, row,hy, ↓reduceIte, show ¬(0 : Int)<0 by decide]
    rw [read_write _ _ _ _ _ _ (by omega : 0 < 4096) (by omega) (by omega)]
    split
    · omega
    split
    · omega
    rfl
  by_cases hz : y-z.y = 1
  · simp only [dist,place,hx,row,hz,↓reduceIte, show ¬(1 : Int)<0 by decide,show (1 : Int) ≠ 0 by decide]
    rw [read_write _ _ _ _ _ _ (by omega : 0 < 4096) (by omega) (by omega)]
    split
    · omega
    split
    · omega
    rfl
  simp only [dist,place,row,hy,hz,↓reduceIte]


theorem written (z : Grid) (o : Nat) (b : r.vals.bound 4094) :
    Around o z r.vals (dist 0 o (place 0 z r)) := by
  have h := ordered 0 o (place 0 z r) z.h
  dsimp only at h
  rw [placed0 z b] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,untouched0 b⟩

def face (h : Side) (i : Nat) : Side :=
  if i%4 = 0 then h else if i%4 = 1 then L h else if i%4 = 2 then L (L h) else L (L (L h))

theorem face_succ (h : Side) (i : Nat) : face h (i+1) = L (face h i) := by
  unfold face
  repeat' first | split | rfl | exact (cycle h).symm | omega

def call (v : Four) := min (min (4*v.a) (4*v.b+1)) (min (4*v.c+2) (4*v.d+3))

theorem call_eq (h : Side) (v : Four) :
    (sweep 0 h v).moves = call v ∧ (sweep 0 h v).heading = face h (call v) := by
  have small (a b : Nat) : smaller a b = min a b := by
    simp [smaller,Bool.cond_eq_ite,Nat.min_def]
  simp only [sweep,small,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.beq_eq]
  split
  · have e : call v %4 = 0 := by unfold call; omega
    exact ⟨by dsimp; unfold call; omega,by simp [face,e]⟩
  split
  · have e : call v %4 = 1 := by unfold call; omega
    exact ⟨by dsimp; unfold call; omega,by simp [face,e]⟩
  split
  · have e : call v %4 = 2 := by unfold call; omega
    exact ⟨by dsimp; unfold call; omega,by simp [face,e]⟩
  have e : call v %4 = 3 := by unfold call; omega
  exact ⟨by dsimp; unfold call; omega,by simp [face,e]⟩

def select (v : Four) (i : Nat) :=
  if i%4 = 0 then v.a else if i%4 = 1 then v.b else if i%4 = 2 then v.c else v.d

theorem read_at (u : Around o z (added n v i) f) :
    f (corner z o (face z.h i)) = (select v i + i/4)%n := by
  obtain ⟨a,b,c,d,_⟩ := u
  unfold added at a b c d
  dsimp only at a b c d
  unfold face select
  split
  · rw [a,show (i+3)/4=i/4 by omega]
  split
  · rw [b,show (i+2)/4=i/4 by omega]
  split
  · rw [c,show (i+1)/4=i/4 by omega]
  exact d

theorem after (u : Around o z (added n v i) f) :
    let p := corner z o (face z.h i)
    Around o z (added n v (i+1)) (fun x => if x=p then (f p+1)%n else f x) := by
  dsimp only
  obtain ⟨a,b,c,d,rest⟩ := u
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := apart z o z.h
  refine ⟨?_,?_,?_,?_,fun p hp => by simp [hp _,rest p hp]⟩
  all_goals
    rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with h|h|h|h <;>
      simp [face,h,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd,
      a,b,c,d,added,Nat.mod_add_mod] <;> apply congrArg (fun x => x%n) <;> omega

variable {i : Nat}

theorem read_turn (l : Law w n t) (u : Around o z (added n v i) f)
    (hv : v.a < n ∧ v.b < n ∧ v.c < n ∧ v.d < n)
    (hi : i ≤ call (waits t v)) :
    w.turns[f (corner z o (face z.h i))]?.getD .left =
      if i = call (waits t v) then .right else .left := by
  have a : select v i < n := by unfold select; repeat' first | split | omega
  have b : i/4 ≤ digit t (select v i) ∧
      (i/4 = digit t (select v i) ↔ i = call (waits t v)) := by
    simp only [call,waits] at hi ⊢
    unfold select
    split
    · constructor <;> omega
    split
    · constructor <;> omega
    split <;> constructor <;> omega
  rw [read_at u,l.wait a b.1]
  simp only [b.2]

theorem bound (l : Law w n t) (a : Good w o z) :
    let r := view 0 z
    r.a < n ∧ r.b < n ∧ r.c < n ∧ r.d < n := by
  have lim (p : Cell) : dist 0 o z p < n := by
    have h := orbit_symbol_lt w z.clock p
    rw [a,l.len] at h
    exact h
  obtain ⟨A,B,C,D⟩ := ordered 0 o z z.h
  simp only [view,← A,← B,← C,← D,lim,and_self]

def During (w : Word) (n o : Nat) (z : Grid) (i : Nat) : Prop :=
  let s := orbit w (z.clock+i)
  s.cell = corner z o (face z.h i) ∧ s.heading = face z.h i ∧
  Around o z (added n (view 0 z) i) s.symbols

theorem before (l : Law w n t) (a : Good w o z)
    (hi : i ≤ call (waits t (view 0 z))) : During w n o z i := by
  induction i with
  | zero =>
    have hv := bound l a
    obtain ⟨ha,hb,hc,hd⟩ := hv
    have e : added n (view 0 z) 0 = view 0 z := by
      simp [added,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd]
    unfold During
    unfold Good at a
    simp only [Nat.add_zero,a,e]
    have h := ordered 0 o z z.h
    exact ⟨rfl,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨p,q,u⟩ := ih (by omega)
    have ht := read_turn l u (bound l a) (by omega)
    rw [ite_eq_right (by omega)] at ht
    unfold During
    rw [Nat.add_succ,orbit]
    simp only [step,State.read,p,q,ht,Parity.turn,corner_step,face_succ,l.len,true_and]
    exact after u

theorem range (l : Law w n t) (z : Grid) (b : Bool) : (result n t z b).vals.bound 4094 := by
  have h (a : Nat) : a%n ≤ 4094+1 := by have := Nat.mod_lt a l.pos; have := l.size; omega
  exact ⟨h _,h _,h _,h _⟩

theorem end_run (l : Law w n t) (a : Good w o z) (go : Bool) :
    let r := result n t z go
    orbit w (z.clock+r.moves+go.toNat) =
      leave go (corner z o r.heading) r.heading (dist 0 o (place 0 z r)) := by
  let r := result n t z go
  obtain ⟨len,dir⟩ := call_eq z.h (waits t (view 0 z))
  have e : r.moves = call (waits t (view 0 z)) := len
  have f : r.heading = face z.h r.moves := dir.trans (congrArg _ len.symm)
  have wr := written z o (range l z go)
  change Around o z (added n (view 0 z) (r.moves+go.toNat)) (dist 0 o (place 0 z r)) at wr
  obtain ⟨p,q,u⟩ := before l a (Nat.le_of_eq e)
  have ht := read_turn l u (bound l a) (Nat.le_of_eq e)
  rw [ite_eq_left e] at ht
  change orbit w (z.clock+r.moves+go.toNat) =
      leave go (corner z o r.heading) r.heading (dist 0 o (place 0 z r))
  rw [f]
  cases go
  · have same := u.unique wr
    simp only [leave,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero]
    rw [← p,← q,← same]
  · have same := (after u).unique wr
    simp only [Bool.toNat_true,orbit,step,State.read,p,q,ht,Parity.turn,l.len,leave,↓reduceIte]
    rw [same]

theorem stopped (l : Law w n t) (a : Good w o z) : Good w o (stop n t z) := by
  exact end_run l a false

theorem moved (l : Law w n t) (a : Good w o z) (ok : (next n t z).ok = true) :
    Good w o (next n t z) := by
  let s := place 0 z (result n t z true)
  have e : orbit w (s.clock+1) = leave true (corner s o s.h) s.h (dist 0 o s) :=
    end_run l a true
  have eq : state o (hop s) = leave true (corner s o s.h) s.h (dist 0 o s) := by
    have h := hop_state 0 o (z:=s) ok
    have a := congrArg State.cell h
    have b := congrArg State.heading h
    change corner (hop s) o (hop s).h = neighbour (corner s o s.h) (Parity.turnRight s.h) at a
    change (hop s).h = Parity.turnRight s.h at b
    unfold state
    rw [a,b,funext (hop_dist 0 o s)]
    rfl
  change orbit w (hop s).clock = state o (hop s)
  rw [eq,hop_clock,e]

open Quick

private theorem branch (p : Bool) (x y : Grid) :
    Bool.rec y x p = if p = true then x else y := by cases p <;> rfl

def issue (n : Nat) (v : Four) (f : Out) (h : Side) (i : Nat) :=
  let a := added n v (i+1)
  f (v.a ^^^ a.a) (v.b ^^^ a.b) (v.c ^^^ a.c) (v.d ^^^ a.d) (i+1) (face h i)

set_option maxHeartbeats 3000000 in
theorem pick_eq (n t : Nat) (v : Four) (f : Out) (h : Side) :
    pick n t v.a v.b v.c v.d f h (L h) (L (L h)) (L (L (L h))) =
    issue n v f h (call (waits t v)) := by
  have aa (x : Nat) : issue n v f h (4*x) =
      f (v.a ^^^ ((v.a+x.succ)%n)) (v.b ^^^ ((v.b+x)%n)) (v.c ^^^ ((v.c+x)%n))
        (v.d ^^^ ((v.d+x)%n)) (4*x+1) h := by
    simp [issue,added,face,show (4*x+1+3)/4=x.succ by omega,show (4*x+1+2)/4=x by omega,
      show (4*x+1+1)/4=x by omega,show (4*x+1)/4=x by omega]
  have bb (x : Nat) : issue n v f h (4*x+1) =
      f (v.a ^^^ ((v.a+x.succ)%n)) (v.b ^^^ ((v.b+x.succ)%n)) (v.c ^^^ ((v.c+x)%n))
        (v.d ^^^ ((v.d+x)%n)) (4*x+2) (L h) := by
    simp only [issue,added,face,show (4*x+1)%4=1 by omega,show (4*x+1+1+3)/4=x.succ by omega,
      show (4*x+1+1+2)/4=x.succ by omega,show (4*x+1+1+1)/4=x by omega,show (4*x+1+1)/4=x by omega]
    rfl
  have cc (x : Nat) : issue n v f h (4*x+2) =
      f (v.a ^^^ ((v.a+x.succ)%n)) (v.b ^^^ ((v.b+x.succ)%n)) (v.c ^^^ ((v.c+x.succ)%n))
        (v.d ^^^ ((v.d+x)%n)) (4*x+3) (L (L h)) := by
    simp only [issue,added,face,show (4*x+2)%4=2 by omega,show (4*x+2+1+3)/4=x.succ by omega,
      show (4*x+2+1+2)/4=x.succ by omega,show (4*x+2+1+1)/4=x.succ by omega,show (4*x+2+1)/4=x by omega]
    rfl
  have dd (x : Nat) : issue n v f h (4*x+3) =
      f (v.a ^^^ ((v.a+x.succ)%n)) (v.b ^^^ ((v.b+x.succ)%n)) (v.c ^^^ ((v.c+x.succ)%n))
        (v.d ^^^ ((v.d+x.succ)%n)) (4*x+4) (L (L (L h))) := by
    simp only [issue,added,face,show (4*x+3)%4=3 by omega,show (4*x+3+1+3)/4=x.succ by omega,
      show (4*x+3+1+2)/4=x.succ by omega,show (4*x+3+1+1)/4=x.succ by omega,
      show (4*x+3+1)/4=x.succ by omega]
    rfl
  simp only [pick,branch,Nat.ble_eq,call,waits,Nat.mul_eq,Nat.add_eq]
  repeat' split
  all_goals try omega
  all_goals
    first
    | rw [show min (min (4*digit t v.a) (4*digit t v.b+1)) (min (4*digit t v.c+2) (4*digit t v.d+3)) = 4*digit t v.a by omega,aa]
    | rw [show min (min (4*digit t v.a) (4*digit t v.b+1)) (min (4*digit t v.c+2) (4*digit t v.d+3)) = 4*digit t v.b+1 by omega,bb]
    | rw [show min (min (4*digit t v.a) (4*digit t v.b+1)) (min (4*digit t v.c+2) (4*digit t v.d+3)) = 4*digit t v.c+2 by omega,cc]
    | rw [show min (min (4*digit t v.a) (4*digit t v.b+1)) (min (4*digit t v.c+2) (4*digit t v.d+3)) = 4*digit t v.d+3 by omega,dd]
  all_goals rfl

theorem arranged (k : Cont) (n t u : Nat) (z : Grid) :
    let v := view 0 z
    feed (tick n t k) z u =
    pick n t v.a v.b v.c v.d (send k z u) z.h (L z.h) (L (L z.h)) (L (L (L z.h))) := by
  cases z with
  | mk x y h =>
    have rd (r x : Nat) : read 0 r x = digit r x := Nat.xor_zero _
    cases h <;> simp only [view,order,corners,rd] <;> rfl

private theorem delivered (k : Cont) (u : Nat) (r : Result) (hr : r.vals.bound 4094) :
    let v := view 0 z
    send k z u (v.a ^^^ r.vals.a) (v.b ^^^ r.vals.b) (v.c ^^^ r.vals.c)
      (v.d ^^^ r.vals.d) (r.moves+1) r.heading =
    feed k (hop (place 0 z r)) (u+upwards r.heading) := by
  obtain ⟨a,b,c,d⟩ := hr
  have h := Quick.changed 0 z.low z.x
  have hh := Quick.changed 0 z.high z.x
  cases e : z.h <;>
    simp only [view,order,corners,send,e,unorder,place] <;>
    rw [h _ _ (by decide) (by omega) (by omega),hh _ _ (by decide) (by omega) (by omega)]
  all_goals cases r with
  | mk head => cases head <;> rfl

theorem one (l : Law w n t) (k : Cont) (u : Nat) (z : Grid) :
    feed (tick n t k) z u =
    feed k (next n t z) (u+upwards (result n t z true).heading) := by
  rw [arranged,pick_eq,next,← delivered k u _ (range l z true)]
  have e := call_eq z.h (waits t (view 0 z))
  simp only [issue,result,e.1,e.2,Bool.toNat_true]

theorem chain_ok (l : Law w n t) (r : Nat) (u : Nat) (y : Int)
    (ok : (feed (walk n t y r) z u).ok = true) : z.ok = true := by
  induction r generalizing u z with
  | zero => exact ok
  | succ r ih =>
    change (feed (tick n t (walk n t y r)) z u).ok = true at ok
    rw [one l] at ok
    exact hop_ok (z:=place 0 z (result n t z true)) (ih _ ok)

theorem run_ok (l : Law w n t) (r u : Nat) (y : Int) (a : Good w o z)
    (coord : z.y = y + r + (↑(2*u) : Int))
    (ok : (feed (walk n t y r) z u).ok = true) :
    Good w o (feed (walk n t y r) z u) := by
  induction r generalizing z u with
  | zero =>
    change Good w o {z with y:=y+↑(2*u)}
    rw [show y+↑(2*u) = z.y by omega]
    exact a
  | succ r ih =>
    have e : feed (walk n t y (r+1)) z u =
        feed (walk n t y r) (next n t z) (u+upwards (result n t z true).heading) :=
      one l _ _ _
    rw [e] at ok ⊢
    refine ih _ (moved l a (chain_ok l _ _ _ ok)) ?_ ok
    unfold next
    cases e : (result n t z true).heading <;>
      simp only [hop,place,e,upwards] <;> omega

theorem sound (l : Law w n t) {r : Nat} {a b : Grid}
    (p : Chain n t r a b) (s : Good w o a) : Good w o b := by
  induction p with
  | part i a b eq ok =>
    subst b
    exact run_ok l i 0 (a.y-i) s (by omega) ok
  | join _ _ _ _ _ _ _ ih ih' => exact ih' (ih s)

theorem from_blank (l : Law w n t) {r : Nat} (p : Chain n t r (start o) z) :
    orbit w (stop n t z).clock = state o (stop n t z) :=
  stopped l (sound l p (start_good w o))

end TurmiteLean.Highways.SingleRight.KernelMachine.Carrier
