import Twenty
import CheckPrefix
import TurmiteLean.CarrierSound
import TurmiteLean.Highways.SingleRight.Observe

/-! A converse for the forced prefix, once a lifted entrance has been reached.
The lift records the number of earlier departures contributed by the missing
backward periods. The proof uses the actual word length for every wrap. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Twenty.Lifted
open _root_.TurmiteLean.Highways.SingleRight.Second.Atlas (Pose hop pose trace_finish finish finish_add lap finish_lap)
variable {m : Nat} {d : Split m} {w : Word} {F : Frame} {T : Nat}

def period (m : Nat) := 56*(m+2)-52
def prior (d : Split m) (z : Cell) :=
  expected (m+2) (z.2-z.1) - reserve d z (period m)

def age (d : Split m) (z : Cell) (i : Nat) := prior d z + countAt d z i

theorem credit_bound (d : Split m) (z : Cell) (i : Nat) :
    reserve d z i ≤ Twenty.departures d (label z) i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    rw [reserve,Twenty.departures,credit]
    split <;> omega

theorem window (d : Split m) (z : Cell) (i : Nat) :
    age d z i + reserve d z (i + period m) =
    expected (m+2) (z.2-z.1) + reserve d z i := by
  have b := credit_bound d z (period m)
  rw [label,period,profile_eq] at b
  have h := accounting d z i
  unfold age prior period
  omega

theorem cap (d : Split m) (z : Cell) (i : Nat) : age d z i ≤ 4*(m+2) := by
  have mo (l : Nat) : reserve d z i ≤ reserve d z (i+l) := by
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih => rw [Nat.add_succ,reserve]; omega
  have h := window d z i
  have e := mo (period m)
  have hm : 6 ≤ m+2 := by have := d.cc; omega
  have lim := (Twenty.maximum (m+2) hm d (z.2-z.1) z.1).1
  rw [← profile_eq d (z.2-z.1) z.1] at h
  change Twenty.departures d (z.2-z.1,z.1%2) (56*(m+2)-52) ≤ _ at lim
  omega

theorem age_shift (d : Split m) (z : Cell) (i : Nat) :
    age d (shift z (2,2)) (i+period m) = age d z i := by
  have move (j : Nat) : reserve d (shift z (2,2)) (j+period m) =
      reserve d (shift z (2,2)) (period m) + reserve d z j := by
    induction j with
    | zero => simp [reserve]
    | succ j ih =>
      have c (p : Cell) : credit (shift z (2,2)) (shift p (2,2)) = credit z p := by
        have h (q : Cell) : label (shift q (2,2)) = label q :=
          ((same_site _ _).mpr ⟨1,by simp [shift],by simp [shift]⟩).symm
        simp only [credit,hit,h]
        simp only [shift,Int.add_le_add_iff_right]
      rw [Nat.succ_add,reserve,ih,show (run m (seed d) (j+period m)).cell =
            shift (run m (seed d) j).cell (2,2) from drift d j,c,reserve]
      omega
  have a := window d z i
  have b := window d (shift z (2,2)) (i+period m)
  rw [move (i+period m),move i,show (shift z (2,2)).2-(shift z (2,2)).1=z.2-z.1 by
        simp [shift];omega] at b
  omega

/- The closed computation reuses the atlas plan, this time weighting a
   departure by its contribution to one particular site's remaining visits. -/
def cost (q : Cell) (p : Pose) : List Bool → Nat
  | [] => 0
  | t::ts => credit q p.1 + cost q (hop p t) ts

theorem add_cost (q : Cell) (p : Pose) (xs ys : List Bool) :
    cost q p (xs++ys) = cost q p xs + cost q (finish p xs) ys := by
  induction xs generalizing p with
  | nil => simp [finish,cost]
  | cons t xs ih => simp [cost,finish,ih,Nat.add_assoc]

theorem physical_cost (d : Split m) (q : Cell) (i : Nat) :
    reserve d q i = cost q initial (trace m (seed d) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [reserve,ih,trace,add_cost]
    have h : initial = pose (seed d) := rfl
    rw [h,trace_finish,cost,cost,Nat.add_zero]
    rfl

theorem square_laps (q : Cell) (p : Pose) (n : Nat) (ts : List Bool) :
    cost q p (List.replicate (4*n) false ++ ts) =
      n * cost q p lap + cost q p ts ∧
    finish p (List.replicate (4*n) false ++ ts) = finish p ts := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : List.replicate (4*(n+1)) false = lap ++ List.replicate (4*n) false := by
      rw [Nat.mul_succ]; simp [List.replicate_succ,lap]
    rw [eq,List.append_assoc,add_cost,finish_add,finish_lap,ih.1,ih.2,Nat.succ_mul]
    exact ⟨by omega,rfl⟩

def tally (d : Split m) (q : Cell) (p : Pose) : List Gap → Nat
  | [] => 0
  | g::gs =>
    let u := hop p true
    let r := List.replicate g.2 false
    credit q p.1 + factor d g.1 * cost q u lap + cost q u r +
      tally d q (finish u r) gs

theorem calc_cost (d : Split m) (q : Cell) (p : Pose) (gs : List Gap) :
    cost q p (encode (gs.map (size d))) = tally d q p gs := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    have a := square_laps q (hop p true) (factor d g.1)
      (List.replicate g.2 false ++ encode (gs.map (size d)))
    simp only [List.map_cons,encode,cost,size,repeat_add,List.append_assoc]
    rw [a.1,add_cost,ih,tally]
    simp only [Nat.add_assoc]

def lift (d : Split m) (z : Cell) := expected (m+2) (z.2-z.1) -
  (tally d z initial plan + tally d.flip z middle plan)

theorem lift_eq (d : Split m) (z : Cell) : prior d z = lift d z := by
  have end1 := (evaluate d (label z) initial plan).2
  rw [plan_eq,halfway] at end1
  unfold prior period lift
  rw [physical_cost,← calc_cost,← calc_cost,plan_eq,plan_eq]
  change _ - cost z initial (physical d) = _
  rw [physical_eq,turns,block,block,add_cost,end1]


def Entry (w : Word) (T : Nat) (F : Frame) (d : Split m) : Prop :=
  (orbit w T).cell = F.place (0,0) ∧ (orbit w T).heading = F.dir .west ∧
  ∀ p, Front p → (orbit w T).symbols (F.place p) = prior d p % w.turns.length ∧
    (seed d).symbols p = prior d p % (m+2)

def Compatible (m : Nat) (w : Word) : Prop :=
  ∀ j < 4*(m+2), w.turns[j%w.turns.length]?.getD .left =
    (word m).turns[j%(m+2)]?.getD .left

def Aligned (w : Word) (T : Nat) (F : Frame) (d : Split m) (i : Nat) : Prop :=
  let s := orbit w (T+i)
  let u := run m (seed d) i
  s.cell = F.place u.cell ∧ s.heading = F.dir u.heading ∧
  ∀ p, Front p → s.symbols (F.place p) = age d p i % w.turns.length ∧
    u.symbols p = age d p i % (m+2)

variable {i : Nat}

theorem turn_eq (h : Aligned w T F d i) (c : Compatible m w) :
    w.turns[(orbit w (T+i)).read]?.getD .left =
    (word m).turns[(run m (seed d) i).read]?.getD .left := by
  let z := (run m (seed d) i).cell
  obtain ⟨a,b⟩ := h.2.2 z (seed_front d i)
  have lt : age d z i < 4*(m+2) := by
    have e := cap d z (i+1)
    rw [age,countAt,ite_eq_left (show z = _ from rfl)] at e
    unfold age
    omega
  rw [State.read,h.1,State.read,a,b]
  exact c _ lt

theorem follows (a : Entry w T F d) (c : Compatible m w) (i : Nat) :
    Aligned w T F d i := by
  induction i with
  | zero => exact ⟨a.1,a.2.1,a.2.2⟩
  | succ i ih =>
    have r := turn_eq ih c
    obtain ⟨x,h,b⟩ := ih
    let z := (run m (seed d) i).cell
    have a := b z (seed_front d i)
    have e : (orbit w (T+i)).read = age d z i % w.turns.length := by
      rw [State.read,x]; exact a.1
    have g : (run m (seed d) i).read = age d z i % (m+2) := a.2
    unfold Aligned
    rw [Nat.add_succ,orbit,run]
    simp only [step,r,h,x,F.turn,F.move,true_and,word_length]
    intro p hp
    obtain ⟨u,v⟩ := b p hp
    simp only [F.inj,u,v,e,g]
    by_cases eq : p=z
    · subst p
      simp only [age,countAt,z,↓reduceIte,Nat.mod_add_mod,Nat.add_assoc,and_self]
    · have ne : p ≠ (run m (seed d) i).cell := eq
      simp only [age,countAt,ne,↓reduceIte,Nat.add_zero,and_self]

def unrotate (F : Frame) (p : Cell) : Cell :=
  match F.north with
  | .north => p
  | .south => (-p.1,-p.2)
  | .west => (p.2,-p.1)
  | .east => (-p.2,p.1)

theorem back (F : Frame) (p q r : Cell) (h : F.place p = shift (F.place q) r) :
    p = shift q (unrotate F r) := by
  cases F with
  | mk b u => cases u <;> apply Prod.ext <;> simp [Frame.place,unrotate,shift] at h ⊢ <;> omega

theorem carried (ne : d ≠ d.flip) (a : Entry w T F d) (c : Compatible m w) :
    Highway (fun i => orbit w (T+i)) (period m) (twice F.unit) := by
  have base := least_period (seed_entry d) ne
  have h (i : Nat) := follows a c i
  refine ⟨base.positive,?_,⟨?_,?_,?_⟩,?_⟩
  · cases F with | mk b u => cases u <;> simp [twice,shift,Frame.unit]
  · intro i _
    unfold period
    rw [(h _).1,(h _).1,drift]
    cases F with | mk b u => cases u <;> simp [Frame.place,twice,shift,Frame.unit] <;> omega
  · intro i
    rw [(h _).2.1,(h _).2.1,period,base.events.heading]
  · intro i
    have e (j : Nat) : (orbit w (T+j)).read = age d (run m (seed d) j).cell j % w.turns.length :=
      by rw [State.read,(h j).1]; exact ((h j).2.2 _ (seed_front d j)).1
    rw [e,e,show (run m (seed d) (i+period m)).cell = _ from drift d i,age_shift]
  · intro start q delta hq path
    apply base.least start q (unrotate F delta) hq
    intro i hi
    have e := path i hi
    rw [(h _).1,(h _).1] at e
    exact back F _ _ _ e

theorem front_bound (d : Split m) (j : Nat) (hj : j < period m) :
    (run m (seed d) j).cell.1 ≤ 6 := by
  have lim : ∀ p ∈ patch, p.1 ≤ 5 := by decide
  by_cases a : j < time d
  · obtain ⟨_,u,_⟩ := execute d
    exact Int.le_trans (lim _ (u.inside j a)) (by decide)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  have b := (propagate (seed_entry d)).1
  obtain ⟨_,u,_⟩ := execute d.flip
  rw [period,← period_eq d] at hj
  have v := lim _ (u.inside k (show k < time d.flip by omega))
  rw [run_add,(follow_forever b k).1.cell,Frame.place_next]
  simp [origin,Frame.place,diag]
  omega

theorem clear (d : Split m) (p : Cell) (h : 6 ≤ p.1) :
    prior d p = 0 ∧ (seed d).symbols p = 0 := by
  have lim : ∀ z ∈ patch, z.1 ≤ 5 := by decide
  have ne : p ∉ patch := fun a => by have := lim _ a; omega
  rw [prior,initial_credit d p _ (fun j hj => Int.le_trans (front_bound d j hj) h)]
  rw [label,period,profile_eq]
  simp [seed,ne]

open KernelMachine in
def gate (n m0 o : Nat) (F : Frame) (d : Split m) (T : Nat) (z : Grid) : Bool :=
  decide (z.clock = T ∧ corner z o z.h = F.place (0,0) ∧ z.h = F.dir .west) &&
  longEnough z F m0 && decide (6 ≤ m0) &&
  (KernelMachine.strip m0).all fun p =>
    if Front p then
      let v := dist 0 o z (F.place p)
      if p.1 < 6 then
        let a := lift d p
        decide (v = a%n ∧ (seed d).symbols p = a%(m+2))
      else decide (v=0)
    else true

open KernelMachine in
theorem empty_row (o : Nat) (z : Grid) (p : Cell)
    (h : p.2-z.y < -(z.below.length : Int) ∨ p.2-z.y > (z.above.length : Int)+1) :
    dist 0 o z p = 0 := by
  have empty : KernelMachine.row z (p.2-z.y) = 0 := by
    rcases h with low | high
    · simp only [KernelMachine.row,show p.2-z.y<0 by omega,↓reduceIte,stack,
        List.getElem?_eq_none (by omega : z.below.length ≤ (-1-(p.2-z.y)).toNat)]
      rfl
    · simp only [KernelMachine.row,show ¬p.2-z.y<0 by omega,show p.2-z.y≠0 by omega,
        show p.2-z.y≠1 by omega,↓reduceIte,stack,
        List.getElem?_eq_none (by omega : z.above.length ≤ (p.2-z.y-2).toNat)]
      rfl
  have e (j : Nat) : read 0 0 j = 0 := by
    change ((0 >>> (12*j)) % 4096) ^^^ 0 = 0
    simp [Nat.shiftRight_eq_div_pow]
  simp [dist,empty,e]

open KernelMachine in
theorem gate_entry {n t o b r : Nat} {z : Grid} (l : Carrier.Law w n t)
    (chain : Carrier.Chain n t r (start o) z)
    (obs : gate n b o F d T (Carrier.stop n t z) = true) :
    Entry w T F d := by
  let u := Carrier.stop n t z
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at obs
  obtain ⟨⟨⟨⟨time,head,dir⟩,enough⟩,bound⟩,cell⟩ := obs
  have a : orbit w T = Carrier.state o u := time ▸ Carrier.from_blank l chain
  refine ⟨by rw [a]; exact head,by rw [a]; exact dir,?_⟩
  intro p hp
  rw [a,l.len]
  change dist 0 o u (F.place p) = _ ∧ _
  have bandp : band p := by
    unfold band
    unfold Front at hp
    omega
  by_cases inside : p ∈ KernelMachine.strip b
  · have e := cell p inside
    by_cases h : p.1 < 6
    · rw [lift_eq]; simpa only [hp,h,↓reduceIte,decide_eq_true_eq] using e
    · have ⟨v,s⟩ := clear d p (by omega)
      rw [v,s]
      simpa [hp,h,u] using e
  · have gt : ¬p.1 ≤ b := fun h => inside (inside_strip bandp h)
    have ⟨v,s⟩ := clear d p (by omega)
    rw [v,s,empty_row]
    · simp
    · unfold band at bandp
      change longEnough u F b = true at enough
      cases F with
      | mk base orient => cases orient <;> simp only [longEnough,decide_eq_true_eq,Frame.place] at enough ⊢ <;> omega



def half (m : Nat) := 28*(m+2)-26
theorem half_drift (he : d = d.flip) (i : Nat) :
    (run m (seed d) (i+half m)).cell = shift (run m (seed d) i).cell (1,1) :=
  (half_period (seed_entry d) he).events.path i (Nat.zero_le _)

theorem age_half (he : d = d.flip) (z : Cell) (i : Nat) :
    age d (shift z (1,1)) (i+half m) = age d z i := by
  have move (j : Nat) : reserve d (shift z (1,1)) (j+half m) =
      reserve d (shift z (1,1)) (half m) + reserve d z j := by
    induction j with
    | zero => simp [reserve]
    | succ j ih =>
      have c (p : Cell) : credit (shift z (1,1)) (shift p (1,1)) = credit z p := by
        have h : label (shift p (1,1)) = label (shift z (1,1)) ↔ label p = label z := by
          rw [same_site,same_site]
          simp only [shift]
          constructor <;> rintro ⟨k,_,_⟩ <;> exact ⟨k,by omega,by omega⟩
        simp only [credit,hit,h]
        simp only [shift,Int.add_le_add_iff_right]
      rw [Nat.succ_add,reserve,ih,show (run m (seed d) (j+half m)).cell =
            shift (run m (seed d) j).cell (1,1) from half_drift he j,c,reserve]
      omega
  have a := window d z i
  have b := window d (shift z (1,1)) (i+half m)
  rw [show i+half m+period m=i+period m+half m by omega,move (i+period m),move i,show (shift z (1,1)).2-(shift z (1,1)).1=z.2-z.1 by
        simp [shift];omega] at b
  omega

theorem half_carried (ne : d = d.flip) (a : Entry w T F d) (c : Compatible m w) :
    Highway (fun i => orbit w (T+i)) (half m) F.unit := by
  have base := half_period (seed_entry d) ne
  have h (i : Nat) := follows a c i
  refine ⟨base.positive,?_,⟨?_,?_,?_⟩,?_⟩
  · cases F with | mk b u => cases u <;> simp [Frame.unit]
  · intro i _
    rw [(h _).1,(h _).1,half_drift ne]
    cases F with | mk b u => cases u <;> simp [Frame.place,shift,Frame.unit] <;> omega
  · intro i
    rw [(h _).2.1,(h _).2.1,half,base.events.heading]
  · intro i
    have e (j : Nat) : (orbit w (T+j)).read = age d (run m (seed d) j).cell j % w.turns.length :=
      by rw [State.read,(h j).1]; exact ((h j).2.2 _ (seed_front d j)).1
    rw [e,e,show (run m (seed d) (i+half m)).cell = _ from half_drift ne i,age_half ne]
  · intro start q delta hq path
    apply base.least start q (unrotate F delta) hq
    intro i hi
    have e := path i hi
    rw [(h _).1,(h _).1] at e
    exact back F _ _ _ e


open _root_.TurmiteLean.Highways.SingleRight.Second.Atlas.Reachability (Agrees same_history)
open _root_.TurmiteLean.Highways.SingleRight.Second.Atlas.Balance (covered)

theorem transfer {B : Nat} {v : Word} (a : Entry w T F d) (c : Compatible m w)
    (bounded : ∀ p, Second.Atlas.FreeTurn.count w p T ≤ B) (k : 4*(m+2) ≤ B)
    (l : B < w.turns.length) (e : Agrees w v B) :
    Entry v T F d ∧ Compatible m v := by
  obtain ⟨x,h,g⟩ := same_history (covered bounded) e
  refine ⟨⟨x.symm.trans a.1,h.symm.trans a.2.1,?_⟩,?_⟩
  · intro p hp
    obtain ⟨u,s⟩ := a.2.2 p hp
    have lo : prior d p ≤ 4*(m+2) := cap d p 0
    rw [Second.Atlas.FreeTurn.symbol,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (bounded _) l),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans lo k) l)] at u
    rw [Second.Atlas.FreeTurn.symbol,← g,u]
    exact ⟨rfl,s⟩
  · intro j hj
    exact (e j (Nat.lt_of_lt_of_le hj k)).symm.trans (c j hj)
#print axioms transfer

#print axioms carried
#print axioms half_carried
#print axioms gate_entry
end TurmiteLean.Highways.SingleRight.Twenty.Lifted
