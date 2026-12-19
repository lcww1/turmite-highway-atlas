import TurmiteLean.Geometry

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Twenty

open _root_.TurmiteLean.Highways.SingleRight.Second.Atlas (Pose hop pose trace_finish finish finish_add lap finish_lap)
variable {m : Nat}

def initial : Pose := ((0,0),.west)
def middle : Pose := ((1,1),.west)
def turns (d : Split m) := block d ++ block d.flip
def physical (d : Split m) := trace m (seed d) (56*(m+2)-52)

theorem physical_eq (d : Split m) : physical d = turns d := by
  unfold physical
  rw [← period_eq d]
  exact (double_entry (seed_entry d)).2

/-- A physical cell modulo repeats by (2,2). The first coordinate is the diagonal. -/
abbrev Class := Int × Int
def label (p : Cell) : Class := (p.2-p.1,p.1%2)

theorem same_site (p q : Cell) : label p = label q ↔
    ∃ i : Int, q.1 = p.1 + 2*i ∧ q.2 = p.2 + 2*i := by
  simp only [label,Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨(q.1-p.1)/2,by omega,by omega⟩
  · rintro ⟨i,h,g⟩
    constructor <;> omega

def hit (q : Class) (p : Cell) : Nat := if label p = q then 1 else 0

def visits (q : Class) (p : Pose) : List Bool → Nat
  | [] => 0
  | t::ts => hit q p.1 + visits q (hop p t) ts

theorem add_visits (q : Class) (p : Pose) (xs ys : List Bool) :
    visits q p (xs++ys) = visits q p xs + visits q (finish p xs) ys := by
  induction xs generalizing p with
  | nil => simp [finish,visits]
  | cons t xs ih => simp [visits,finish,ih,Nat.add_assoc]

/-- Count departures, with the last arrival excluded. -/
def departures (d : Split m) (q : Class) : Nat → Nat
  | 0 => 0
  | i+1 => departures d q i + hit q (run m (seed d) i).cell

theorem physical_visits (d : Split m) (q : Class) (i : Nat) :
    departures d q i = visits q initial (trace m (seed d) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [departures,ih,trace,add_visits]
    have h : initial = pose (seed d) := rfl
    rw [h,trace_finish,visits,visits,Nat.add_zero]
    rfl

theorem laps (q : Class) (p : Pose) (n : Nat) (ts : List Bool) :
    visits q p (List.replicate (4*n) false ++ ts) =
      n * visits q p lap + visits q p ts ∧
    finish p (List.replicate (4*n) false ++ ts) = finish p ts := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : List.replicate (4*(n+1)) false = lap ++ List.replicate (4*n) false := by
      rw [Nat.mul_succ]; simp [List.replicate_succ,lap]
    rw [eq,List.append_assoc,add_visits,finish_add,finish_lap,ih.1,ih.2,Nat.succ_mul]
    exact ⟨by omega,rfl⟩

/- A symbolic gap is a right, a variable number of four-left laps,
   then a fixed number of lefts. The fixed tail may itself contain laps. -/
inductive Slot where | fixed | span | a | b | c
abbrev Gap := Slot × Nat

def factor (d : Split m) : Slot → Nat
  | .fixed => 0
  | .span => m-1
  | .a => d.a
  | .b => d.b
  | .c => d.c

def size (d : Split m) (g : Gap) := 4 * factor d g.1 + g.2

def plan : List Gap :=
  [(.fixed,0),(.fixed,5),(.fixed,1),(.fixed,1),(.span,4),(.a,0),(.a,0),
   (.fixed,1),(.fixed,2),(.fixed,8),(.fixed,4),(.span,0),(.span,0),
   (.fixed,2),(.span,5),(.fixed,6),(.fixed,0),(.b,4),(.b,0),(.c,6),(.c,0)]

theorem plan_eq (d : Split m) : plan.map (size d) = gaps d := by
  have := d.cc
  simp [plan,size,factor,gaps,Nat.mul_add] <;> omega

structure Row where
  base : Nat
  span : Nat
  a : Nat
  b : Nat
  c : Nat

def Row.value (r : Row) (d : Split m) :=
  r.base + r.span * (m-1) + r.a * d.a + r.b * d.b + r.c * d.c

def bump (r : Row) (s : Slot) (v w : Nat) : Row :=
  ⟨r.base+v, r.span + (match s with | .span => w | _ => 0),
    r.a + (match s with | .a => w | _ => 0),
    r.b + (match s with | .b => w | _ => 0),
    r.c + (match s with | .c => w | _ => 0)⟩

theorem bump_value (r : Row) (s : Slot) (v w : Nat) (d : Split m) :
    (bump r s v w).value d = r.value d + v + factor d s * w := by
  cases s <;> simp [bump,Row.value,factor,Nat.add_mul,Nat.mul_comm w] <;> omega

def row (q : Class) (p : Pose) : List Gap → Row
  | [] => ⟨0,0,0,0,0⟩
  | g::gs =>
    let u := hop p true
    let t := List.replicate g.2 false
    bump (row q (finish u t) gs) g.1 (hit q p.1 + visits q u t) (visits q u lap)

def stop (p : Pose) : List Gap → Pose
  | [] => p
  | g::gs => stop (finish (hop p true) (List.replicate g.2 false)) gs

theorem repeat_add (r s : Nat) :
    List.replicate (r+s) false = List.replicate r false ++ List.replicate s false := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem evaluate (d : Split m) (q : Class) (p : Pose) (gs : List Gap) :
    visits q p (encode (gs.map (size d))) = (row q p gs).value d ∧
    finish p (encode (gs.map (size d))) = stop p gs := by
  induction gs generalizing p with
  | nil => simp [encode,visits,finish,row,Row.value,stop]
  | cons g gs ih =>
    have a := laps q (hop p true) (factor d g.1)
      (List.replicate g.2 false ++ encode (gs.map (size d)))
    have b := ih (finish (hop p true) (List.replicate g.2 false))
    simp only [List.map_cons,encode,visits,finish,size,repeat_add,List.append_assoc]
    rw [a.1,a.2,add_visits,finish_add,b.1,b.2,row,stop]
    rw [bump_value]
    exact ⟨by omega,rfl⟩

/-- Full translated window at n = 6, then increase per additional letter. -/
def profile (k : Int) : Nat × Nat :=
  if k = -4 then (3,1) else if k = -3 then (7,2) else
  if k = -2 then (12,3) else if k = -1 then (17,4) else
  if k = 0 then (23,4) else if k = 1 then (24,4) else
  if k = 2 then (16,3) else if k = 3 then (14,2) else
  if k = 4 then (13,2) else if k = 5 then (9,2) else
  if k = 6 then (4,1) else (0,0)

def expected (n : Nat) (k : Int) := (profile k).1 + (profile k).2 * (n-6)

/-- Pair the two blocks. Each free coefficient must agree with its partner. -/
def Balanced (r s : Row) (p : Nat × Nat) : Prop :=
  s.a = r.a ∧ s.b = r.b ∧ s.c = r.c ∧
  r.base + s.base + 3*(r.span+s.span) + 4*r.a + 2*r.b = p.1 ∧
  r.span+s.span+r.a+r.b+r.c = p.2

instance (r s : Row) (p : Nat × Nat) : Decidable (Balanced r s p) := by
  unfold Balanced
  infer_instance

theorem from_balance (d : Split m) (r s : Row) (k : Int)
    (h : Balanced r s (profile k)) : r.value d + s.value d.flip = expected (m+2) k := by
  obtain ⟨ha,hb,hc,h₀,h₁⟩ := h
  have := d.cc
  have u : m-1 = 3 + (m+2-6) := by omega
  have a : d.a+d.A = 4+(m+2-6) := by have := d.aa; omega
  have b : d.b+d.B = 2+(m+2-6) := by have := d.bb; omega
  have c : d.c+d.C = m+2-6 := by omega
  have ea := congrArg (r.a * ·) a
  have eb := congrArg (r.b * ·) b
  have ec := congrArg (r.c * ·) c
  simp only [Nat.mul_add,Nat.mul_comm r.a 4,Nat.mul_comm r.b 2] at ea eb ec
  simp only [Row.value,Split.flip,ha,hb,hc,expected,← h₀,← h₁,u,Nat.add_mul,
    Nat.mul_add,Nat.mul_comm 3]
  omega

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def diagonals : List Int := [-4,-3,-2,-1,0,1,2,3,4,5,6]

theorem checked_rows : diagonals.all (fun k => ([0,1] : List Int).all fun j =>
    decide (Balanced (row (k,j) initial plan) (row (k,j) middle plan) (profile k))) = true := by
  decide +kernel

theorem halfway : stop initial plan = middle := by decide +kernel

theorem bounds (k : Int) : k ∈ diagonals ↔ -4 ≤ k ∧ k ≤ 6 := by
  simp [diagonals]
  omega

theorem off_strip (d : Split m) (k x : Int) (hk : k ∉ diagonals) (i : Nat) :
    departures d (k,x%2) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := seed_front d i
    have bad : label (run m (seed d) i).cell ≠ (k,x%2) := by
      intro he
      apply hk
      have eq : (run m (seed d) i).cell.2 - (run m (seed d) i).cell.1 = k :=
        congrArg Prod.fst he
      rw [bounds,← eq]
      exact ⟨h.1,h.2.1⟩
    simp [departures,ih,hit,bad]

theorem profile_eq (d : Split m) (k x : Int) :
    departures d (k,x%2) (56*(m+2)-52) = expected (m+2) k := by
  by_cases hk : k ∈ diagonals
  · have hx : x%2 ∈ ([0,1] : List Int) := by simp; omega
    have a := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked_rows k hk) _ hx)
    have first := evaluate d (k,x%2) initial plan
    have second := evaluate d.flip (k,x%2) middle plan
    rw [plan_eq,halfway] at first
    rw [plan_eq] at second
    rw [physical_visits]
    change visits _ initial (physical d) = _
    rw [physical_eq,turns,block,block,add_visits,first.1,first.2,second.1]
    exact from_balance d _ _ _ a
  · rw [off_strip d k x hk]
    rw [bounds] at hk
    unfold expected profile
    repeat' first | split | (simp; done) | (simp; omega)

theorem maximum (n : Nat) (hn : 6 ≤ n) (d : Split (n-2)) (k x : Int) :
    departures d (k,x%2) (56*n-52) ≤ 4*n ∧
    (departures d (k,x%2) (56*n-52) = 4*n ↔ k = 1) := by
  have h := profile_eq d k x
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
  rw [h]
  unfold expected profile
  repeat' first | split | (simp; done) | (simp; omega)

/-- Each departure no further forward than z reserves one future visit to z
    if it lies in the same translation class. -/
def credit (z p : Cell) : Nat := if p.1 ≤ z.1 then hit (label z) p else 0

theorem advance (z p : Cell) :
    credit z (shift p (2,2)) + (if z = p then 1 else 0) = credit z p := by
  have eq : label (shift p (2,2)) = label p :=
    ((same_site _ _).mpr ⟨1,by simp [shift],by simp [shift]⟩).symm
  unfold credit hit
  rw [eq]
  by_cases hc : label p = label z
  · obtain ⟨i,h,g⟩ := (same_site _ _).mp hc
    by_cases hp : z = p
    · subst z; simp [shift]; omega
    have ne : i ≠ 0 := by intro e; apply hp; apply Prod.ext <;> omega
    simp [hc,hp,shift]
    split <;> split <;> omega
  · have ne : z ≠ p := by rintro rfl; exact hc rfl
    simp [hc,ne]

def countAt (d : Split m) (z : Cell) : Nat → Nat
  | 0 => 0
  | i+1 => countAt d z i + if z = (run m (seed d) i).cell then 1 else 0

def reserve (d : Split m) (z : Cell) : Nat → Nat
  | 0 => 0
  | i+1 => reserve d z i + credit z (run m (seed d) i).cell

theorem drift (d : Split m) (i : Nat) :
    (run m (seed d) (i + (56*(m+2)-52))).cell = shift (run m (seed d) i).cell (2,2) := by
  rw [← period_eq d]
  exact (double_events (seed_entry d)).path i (Nat.zero_le _)

/-- Slide the period window by one physical step. -/
theorem accounting (d : Split m) (z : Cell) (i : Nat) :
    reserve d z (i + (56*(m+2)-52)) + countAt d z i =
    reserve d z (56*(m+2)-52) + reserve d z i := by
  induction i with
  | zero => simp [countAt,reserve]
  | succ i ih =>
    rw [Nat.succ_add,reserve,drift,countAt,reserve]
    have := advance z (run m (seed d) i).cell
    omega

theorem ceiling (d : Split m) (t : Nat) :
    ∃ b : Int, ∀ i < t, (run m (seed d) i).cell.1 ≤ b := by
  induction t with
  | zero => exact ⟨0, by intros; omega⟩
  | succ t ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (run m (seed d) t).cell.1,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · have := h i hl; omega
    · omega

theorem escapes (d : Split m) (l i : Nat) :
    -5 + 2*(l : Int) ≤ (run m (seed d) (i + l*(56*(m+2)-52))).cell.1 := by
  induction l with
  | zero =>
    have h := (seed_front d i).2.2
    simp
    rcases h with h|h <;> omega
  | succ l ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,drift]
    simp only [shift]
    omega

theorem initial_credit (d : Split m) (z : Cell) (t : Nat)
    (h : ∀ i < t, (run m (seed d) i).cell.1 ≤ z.1) :
    reserve d z t = departures d (label z) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [reserve,departures,ih (fun i hi => h i (by omega))]
    simp [credit,h t (by omega)]

theorem spent (d : Split m) (z : Cell) (t : Nat)
    (h : ∀ i ≥ t, z.1 < (run m (seed d) i).cell.1) (l : Nat) :
    reserve d z (t+l) = reserve d z t := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Nat.add_succ,reserve,ih]
    simp [credit,Int.not_le.mpr (h (t+l) (by omega))]

/-- Uniform in the diagonal and parity. A fixed site sufficiently far ahead
    eventually receives exactly the class count, over the whole infinite walk. -/
theorem eventual (d : Split m) :
    ∃ b : Int, ∀ z : Cell, b ≤ z.1 → ∃ t, ∀ i ≥ t,
    countAt d z i = expected (m+2) (z.2-z.1) := by
  obtain ⟨b,hb⟩ := ceiling d (56*(m+2)-52)
  refine ⟨b,fun z hz => ?_⟩
  let l := z.1.toNat+4
  let t := l*(56*(m+2)-52)
  have h : ∀ i ≥ t, z.1 < (run m (seed d) i).cell.1 := by
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    have u := escapes d l j
    have w : z.1 < -5 + 2*(l : Int) := by unfold l; omega
    exact Int.lt_of_lt_of_le w u
  refine ⟨t,fun i hi => ?_⟩
  have a := accounting d z i
  rw [spent d z i (fun j hj => h j (by omega)),
      initial_credit d z _ (fun j hj => Int.le_trans (hb _ hj) hz),label,profile_eq] at a
  omega

theorem busiest_site (n : Nat) (hn : 6 ≤ n) (d : Split (n-2)) :
    ∃ b : Int, ∀ z : Cell, b ≤ z.1 → ∃ t, ∀ i ≥ t,
      countAt d z i ≤ 4*n ∧ (countAt d z i = 4*n ↔ z.2-z.1 = 1) := by
  obtain ⟨b,hb⟩ := eventual d
  refine ⟨b,fun z hz => ?_⟩
  obtain ⟨t,ht⟩ := hb z hz
  refine ⟨t,fun i hi => ?_⟩
  rw [ht i hi,← profile_eq d (z.2-z.1) z.1,Nat.sub_add_cancel (by omega : 2 ≤ n)]
  exact maximum n hn d _ _

/-- Find the zero-based j-th visit to this very cell. -/
theorem select_visit (d : Split m) (z : Cell) (j i : Nat) (h : j < countAt d z i) :
    ∃ u, countAt d z u = j ∧ z = (run m (seed d) u).cell := by
  induction i with
  | zero => simp [countAt] at h
  | succ i ih =>
    by_cases a : j < countAt d z i
    · exact ih a
    rw [countAt] at h
    split at h
    · exact ⟨i,by omega,by assumption⟩
    · omega

/-- No finite prelude can mark an unbounded tail of the busiest diagonal. -/
theorem fresh (w : Word) (T : Nat) (F : Cell → Cell) (hf : Function.Injective F) :
    ∃ b : Int, ∀ z : Cell, b ≤ z.1 → (orbit w T).symbols (F z) = 0 := by
  induction T with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ T ih =>
    obtain ⟨b,hb⟩ := ih
    suffices ∃ c : Int, ∀ z : Cell, c ≤ z.1 → F z ≠ (orbit w T).cell by
      obtain ⟨c,hc⟩ := this
      refine ⟨max b c,fun z hz => ?_⟩
      simp [orbit,step,hc z (by omega),hb z (by omega)]
    by_cases h : ∃ z, F z = (orbit w T).cell
    · obtain ⟨z,hz⟩ := h
      refine ⟨z.1+1,fun y hy e => ?_⟩
      have := hf (e.trans hz.symm)
      subst y
      omega
    · exact ⟨0,fun z _ hz => h ⟨z,hz⟩⟩

theorem read_count (w : Word) (X : Nat → State)
    (stepX : ∀ t, X (t+1) = step w (X t)) (d : Split m) (z v : Cell)
    (empty : (X 0).symbols v = 0)
    (agree : ∀ i, v = (X i).cell ↔ z = (run m (seed d) i).cell) (i : Nat) :
    (X i).symbols v = countAt d z i % w.turns.length := by
  induction i with
  | zero => simp [countAt,empty]
  | succ i ih =>
    rw [stepX,countAt]
    by_cases e : v = (X i).cell
    · have old : (X i).read = countAt d z i % w.turns.length := by
        rw [State.read,← e,ih]
      simp [step,old,e,(agree i).mp e,Nat.mod_add_mod]
    · have ne : z ≠ (run m (seed d) i).cell := mt (agree i).mpr e
      simp [step,e,ne,ih]

/-- At an aligned phase, F embeds the future positions and f transports turns.
    The identity and a whole-word mirror are the two intended choices of f.
    The common prefix is a conclusion, with no assumptions on future colours. -/
theorem forced_prefix (n : Nat) (hn : 6 ≤ n) (d : Split (n-2))
    (w : Word) (T : Nat) (F : Cell → Cell) (hf : Function.Injective F) (f : Rotor → Rotor)
    (path : ∀ i, (orbit w (T+i)).cell = F (run (n-2) (seed d) i).cell)
    (turns_match : ∀ i, w.turns[(orbit w (T+i)).read]?.getD .left =
      f ((word (n-2)).turns[(run (n-2) (seed d) i).read]?.getD .left)) :
    ∀ j < 4*n, w.turns[j % w.turns.length]?.getD .left =
      f (if j%n = n-2 then .right else .left) := by
  obtain ⟨b,hb⟩ := busiest_site n hn d
  obtain ⟨c,hc⟩ := fresh w T F hf
  let x := max 10 (max b c)
  let z : Cell := (x,x+1)
  have a : b ≤ z.1 ∧ c ≤ z.1 ∧ 10 ≤ z.1 ∧ z.2-z.1 = 1 := by
    unfold z x
    simp only
    omega
  obtain ⟨t,ht⟩ := hb z a.1
  have length := (ht t (Nat.le_refl _)).2.mpr a.2.2.2
  have empty : (seed d).symbols z = 0 := by
    have lim : ∀ p ∈ patch, p.1 ≤ 8 := by decide
    have ne : z ∉ patch := fun hz => by have := lim z hz; omega
    simp [seed,ne]
  intro j hj
  obtain ⟨i,hi,e⟩ := select_visit d z j t (by omega)
  have r := read_count w (fun k => orbit w (T+k)) (fun _ => rfl) d z (F z)
    (hc z a.2.1) (fun k => by rw [path]; exact hf.eq_iff) i
  have s := read_count (word (n-2)) (run (n-2) (seed d)) (fun _ => rfl) d z z
    empty (fun _ => Iff.rfl) i
  have eq := turns_match i
  rw [State.read,path,← e,r,State.read,← e,s,hi,word_length,
    Nat.sub_add_cancel (by omega : 2 ≤ n),turn_rule] at eq
  exact eq

#print axioms profile_eq
#print axioms busiest_site
#print axioms forced_prefix
end TurmiteLean.Highways.SingleRight.Twenty
