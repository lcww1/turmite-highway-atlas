import TurmiteLean.FreeTurn

/-! A finite characterisation of blank realisability for any chosen split.
A test of a finite prelude is sufficient. Conversely every infinite aligned
realisation must eventually pass this particular unwrapped test. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Reachability
open Lift Multiplicity FreeTurn

variable {m : Nat} {d : Split m} {w v : Word} {T : Nat} {F : Frame}

def ahead (k : Nat) (p : Cell) := (p.1+2*(k:Int),p.2+2*(k:Int))

theorem head_succ (k : Nat) (p : Cell) :
    ahead (k+1) p = shift (ahead k p) (2,2) := by
  simp [ahead,shift];omega

theorem head_zero (p : Cell) : ahead 0 p = p := by simp [ahead]

def advance (F : Frame) : Nat → Frame
  | 0 => F
  | k+1 => (advance F k).next.next

theorem place (F : Frame) (k : Nat) (p : Cell) :
    (advance F k).place p = F.place (ahead k p) := by
  induction k generalizing p with
  | zero => rw [advance,head_zero]
  | succ k ih =>
    rw [advance,Frame.place_next,Frame.place_next,ih]
    congr 1
    simp [ahead,diag]; omega

theorem direction (F : Frame) (k : Nat) (h : Side) : (advance F k).dir h = F.dir h := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem slide (d : Split m) (p : Cell) (k : Nat) :
    age d (ahead k p) (k*Lift.period m) = prior d p := by
  induction k with
  | zero => rw [head_zero,Nat.zero_mul];rfl
  | succ k ih => rw [head_succ,Nat.succ_mul,age_shift,ih]

theorem returns (d : Split m) (k : Nat) :
    Second.Entry d (advance origin k) (run m (seed d) (k*Lift.period m)) := by
  induction k with
  | zero => rw [Nat.zero_mul];exact seed_entry d
  | succ k ih =>
    rw [Nat.succ_mul,run_add]
    have b := (double_entry ih).1
    rw [period_eq] at b
    exact b

theorem untranslated (k : Nat) (p : Cell) :
    (advance origin k).place p = ahead k p := by
  rw [place]
  simp [origin,Frame.place]

theorem seed_count (d : Split m) (p : Cell) (hp : zone p) :
    (seed d).symbols p = prior d p % (m+2) := by
  let k := 6 + (-p.1).toNat
  let q := ahead k p
  have large : 5 ≤ q.1 := by unfold q ahead k;dsimp;omega
  have ⟨u,g⟩ := Lift.clear d q large
  have same := (returns d k).tape p hp
  rw [untranslated] at same
  have tally (i : Nat) :
      (run m (seed d) i).symbols q = countAt d q i % (m+2) := by
    induction i with
    | zero => simp [run,g,countAt]
    | succ i ih =>
      rw [run,countAt]
      by_cases h : q = (run m (seed d) i).cell
      · have eq : (run m (seed d) i).read = countAt d q i % (m+2) := by
          rw [State.read,← h,ih]
        simp [step,eq,h,Nat.mod_add_mod]
      · simp [step,h,ih]
  have bound := slide d p k
  change prior d q + countAt d q _ = _ at bound
  rw [u,Nat.zero_add] at bound
  rw [← same,← bound]
  exact tally _

/-- A full aligned realisation, allowing any rotation and translation. -/
structure AlignedWalk (w : Word) (d : Split m) (T : Nat) (F : Frame) : Prop where
  cell : ∀ i, (orbit w (T+i)).cell = F.place (run m (seed d) i).cell
  face : ∀ i, (orbit w (T+i)).heading = F.dir (run m (seed d) i).heading
  turns : ∀ i, w.turns[(orbit w (T+i)).read]?.getD .left =
    (word m).turns[(run m (seed d) i).read]?.getD .left

/-- Unwrapped means the actual number of departures, before reducing modulo anything. -/
structure RawEntry (w : Word) (d : Split m) (T : Nat) (F : Frame) : Prop where
  cell : (orbit w T).cell = F.place (0,0)
  face : (orbit w T).heading = F.dir .east
  visits : ∀ p, zone p → FreeTurn.count w (F.place p) T = prior d p

theorem RawEntry.lift (a : RawEntry w d T F) : Lift.Entry w T F d := by
  refine ⟨a.cell,a.face,fun p hp => ⟨?_,seed_count d p hp⟩⟩
  rw [symbol,a.visits p hp]

theorem realised (a : Lift.Entry w T F d) (c : Compatible m w) : AlignedWalk w d T F :=
  ⟨fun i => (follows a c i).1,fun i => (follows a c i).2.1,fun i => turn_eq (follows a c i) c⟩

theorem AlignedWalk.compatible (a : AlignedWalk w d T F) : Compatible m w := by
  have lo : 5 ≤ m+2 := by have := d.aa;omega
  have p := forced_prefix (m+2) lo d w T F.place (fun _ _ h => (F.inj _ _).mp h)
    id a.cell a.turns
  intro j hj
  rw [turn_rule]
  exact p j hj

theorem far (w : Word) (T : Nat) (F : Frame) :
    ∃ b : Int, ∀ p : Cell, b ≤ p.1 → FreeTurn.count w (F.place p) T = 0 := by
  induction T with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ T ih =>
    obtain ⟨b,hb⟩ := ih
    suffices ∃ c : Int, ∀ p : Cell, c ≤ p.1 → F.place p ≠ (orbit w T).cell by
      obtain ⟨c,hc⟩ := this
      exact ⟨max b c,fun p hp => by simp [FreeTurn.count,hc p (by omega),hb p (by omega)]⟩
    by_cases a : ∃ p, F.place p = (orbit w T).cell
    · obtain ⟨p,hp⟩ := a
      refine ⟨p.1+1,fun q hq e => ?_⟩
      have := (F.inj q p).mp (e.trans hp.symm)
      subst q;omega
    · exact ⟨0,fun q _ e => a ⟨q,e⟩⟩

theorem total (a : AlignedWalk w d T F) (p : Cell) (i : Nat) :
    FreeTurn.count w (F.place p) (T+i) = FreeTurn.count w (F.place p) T + countAt d p i := by
  induction i with
  | zero => simp [countAt]
  | succ i ih =>
    rw [Nat.add_succ,FreeTurn.count,ih,countAt,a.cell]
    simp only [F.inj,Nat.add_assoc]

theorem attained (a : AlignedWalk w d T F) :
    ∃ k, RawEntry w d (T+k*Lift.period m) (advance F k) := by
  obtain ⟨b,hb⟩ := far w T F
  let k := b.toNat+6
  have h := returns d k
  refine ⟨k,?_,?_,?_⟩
  · rw [a.cell,h.cell,untranslated,place]
    rfl
  · rw [a.face,h.heading,direction,direction]
    rfl
  · intro p hp
    have x : -5 ≤ p.1 := by
      have u := hp.2.2
      unfold lower at u
      repeat' first | split at u | omega
    have hi : b ≤ (ahead k p).1 ∧ 5 ≤ (ahead k p).1 := by
      unfold ahead k;dsimp;omega
    rw [place,total a,hb _ hi.1,Nat.zero_add]
    have z := slide d p k
    rw [age,(Lift.clear d _ hi.2).1,Nat.zero_add] at z
    exact z

theorem characterisation (w : Word) (d : Split m) :
    (∃ T F, AlignedWalk w d T F) ↔ Compatible m w ∧ ∃ T F, RawEntry w d T F := by
  constructor
  · rintro ⟨T,F,a⟩
    obtain ⟨k,h⟩ := attained a
    exact ⟨a.compatible,_,_,h⟩
  · rintro ⟨c,T,F,h⟩
    exact ⟨T,F,realised h.lift c⟩

/-- Prefix comparison uses the *infinite cyclic spelling* of each word. -/
def letter (w : Word) (j : Nat) := w.turns[j%w.turns.length]?.getD .left
def Agrees (w v : Word) (B : Nat) := ∀ j < B, letter w j = letter v j

def Covers (w : Word) (T B : Nat) :=
  ∀ j < T, FreeTurn.count w (orbit w j).cell j < B

theorem covers_clock (w : Word) (T : Nat) : Covers w T T := by
  have bound (p : Cell) (j : Nat) : FreeTurn.count w p j ≤ j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [FreeTurn.count]
      split <;> omega
  exact fun j hj => Nat.lt_of_le_of_lt (bound _ _) hj

variable {B : Nat}

theorem same_history (a : Covers w T B) (e : Agrees w v B) :
    (orbit w T).cell = (orbit v T).cell ∧ (orbit w T).heading = (orbit v T).heading ∧
      ∀ p, FreeTurn.count w p T = FreeTurn.count v p T := by
  induction T with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ T ih =>
    obtain ⟨p,h,g⟩ := ih (fun j hj => a j (by omega))
    have eq := e _ (a T (Nat.lt_succ_self _))
    have r : w.turns[(orbit w T).read]?.getD .left = v.turns[(orbit v T).read]?.getD .left := by
      rw [State.read,State.read,symbol,symbol]
      rw [← p,← g]
      exact eq
    simp [orbit,step,r,p,h,FreeTurn.count,g]

theorem extend (a : RawEntry w d T F) (c : Compatible m w) (h : limit m ≤ B)
    (u : Covers w T B) (e : Agrees w v B) :
    RawEntry v d T F ∧ Compatible m v := by
  obtain ⟨p,q,g⟩ := same_history u e
  refine ⟨⟨p.symm.trans a.cell,q.symm.trans a.face,fun x hx => ?_⟩,?_⟩
  · exact (g _).symm.trans (a.visits x hx)
  · intro j hj
    exact (e j (Nat.lt_of_lt_of_le hj h)).symm.trans (c j hj)

/-- A proper power would have a positive period no more than half the length. -/
def Primitive (w : Word) : Prop :=
  ∀ q, 0 < q → 2*q ≤ w.turns.length → ¬∀ j, letter w j = letter w (j+q)

def pad (w : Word) (B r : Nat) (h : 0 < B) : Word :=
  ⟨(List.range B).map (letter w) ++ List.replicate (B+r) .left,
   by intro a; have t := congrArg List.length a; simp at t; omega⟩

theorem pad_len (w : Word) (r : Nat) (h : 0 < B) :
    (pad w B r h).turns.length = B+(B+r) := by simp [pad]

theorem pad_agrees (w : Word) (r : Nat) (h : 0 < B) : Agrees w (pad w B r h) B := by
  intro j hj
  have e : j%(pad w B r h).turns.length = j :=
    Nat.mod_eq_of_lt (by rw [pad_len];omega)
  unfold letter at *
  rw [e]
  simp only [pad,List.getElem?_append_left (by simpa using hj : j<((List.range B).map (letter w)).length)]
  simp [hj,letter]

theorem pad_left (w : Word) (r : Nat) (h : 0 < B) (j : Nat) (hj : B ≤ j) :
    (pad w B r h).turns[j]?.getD .left = .left := by
  simp only [pad,List.getElem?_append_right (by simpa using hj : ((List.range B).map (letter w)).length ≤ j)]
  simp [List.getElem?_replicate]
  split <;> rfl

theorem primitive (c : Compatible m w) (b : limit m ≤ B) (r : Nat) (h : 0 < B) :
    Primitive (pad w B r h) := by
  let v := pad w B r h
  intro q hq hlen per
  have sz : v.turns.length = B+(B+r) := pad_len w r h
  change 2*q ≤ v.turns.length at hlen
  have hl (j : Nat) (lo : B ≤ j) (hi : j<v.turns.length) : letter v j = .left := by
    rw [letter,Nat.mod_eq_of_lt hi]
    exact pad_left w r h j lo
  have induction_step (k j : Nat) (a : B≤j+k) (l : j<v.turns.length) : letter v j = .left := by
    induction k generalizing j with
    | zero => exact hl j (by omega) l
    | succ k ih =>
      by_cases z : B≤j
      · exact hl j z l
      · exact (per j).trans (ih (j+q) (by omega) (by omega))
  have hm : m < limit m := by unfold limit;omega
  have first : letter w m = .right := by
    rw [letter,c m hm,turn_rule,Nat.mod_eq_of_lt (by omega : m < m+2)]
    simp
  have last := (pad_agrees w r h m (Nat.lt_of_lt_of_le hm b)).trans
    (induction_step B m (by omega) (by omega))
  rw [first] at last
  contradiction

theorem family (a : RawEntry w d T F) (c : Compatible m w)
    (b : limit m ≤ B) (u : Covers w T B) (r : Nat) :
    ∃ v : Word, v.turns.length = B+(B+r) ∧ Primitive v ∧
       AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) (Lift.period m) (twice F.unit) := by
  have h : 0 < B := by unfold limit at b;omega
  obtain ⟨a',c'⟩ := extend a c b u (pad_agrees w r h)
  exact ⟨pad w B r h,pad_len w r h,primitive c b r h,realised a'.lift c',carried a'.lift c'⟩

theorem arbitrarily_long (a : AlignedWalk w d T F) :
    ∃ B U G, ∀ r : Nat, ∃ v : Word, v.turns.length = B+r ∧ Primitive v ∧
      AlignedWalk v d U G ∧ Highway (fun i => orbit v (U+i)) (Lift.period m) (twice G.unit) := by
  obtain ⟨k,h⟩ := attained a
  let U := T+k*Lift.period m
  let b := U + limit m
  refine ⟨b+b,U,advance F k,fun r => ?_⟩
  have cap : Covers w U b := fun j hj => Nat.lt_of_lt_of_le (covers_clock w U j hj) (by unfold b;omega)
  rw [Nat.add_assoc]
  exact family h a.compatible (by unfold b;omega) cap r


/-- Check a finite tape. The last clause bounds just the positions in
    the finite prelude. The coordinate map is a signed permutation. -/
def FiniteGate (w : Word) (d : Split m) (T : Nat) (F : Frame) (b : Nat) : Prop :=
  (orbit w T).cell = F.place (0,0) ∧ (orbit w T).heading = F.dir .east ∧ 5 ≤ b ∧
  (∀ p ∈ KernelMachine.strip b, zone p → FreeTurn.count w (F.place p) T = Lift.lift d p) ∧
  (∀ i < T, (unrotate F ((orbit w i).cell.1 - F.base.1,
                        (orbit w i).cell.2 - F.base.2)).1 ≤ b)

def coord (F : Frame) (p : Cell) :=
  (unrotate F (p.1-F.base.1,p.2-F.base.2)).1

theorem invert (F : Frame) (p : Cell) : coord F (F.place p) = p.1 := by
  cases F with
  | mk a u => cases u <;> simp [coord,unrotate,Frame.place] <;> omega

theorem finite_gate :
    RawEntry w d T F ↔ ∃ b, FiniteGate w d T F b := by
  constructor
  · intro a
    have lim (i : Nat) : ∃ b : Nat, 5 ≤ b ∧ ∀ j < i, coord F (orbit w j).cell ≤ b := by
      induction i with
      | zero => exact ⟨5,by decide,fun _ h => by omega⟩
      | succ i ih =>
        obtain ⟨b,h,u⟩ := ih
        refine ⟨max b (coord F (orbit w i).cell).toNat,by omega,fun j hj => ?_⟩
        by_cases e : i = j
        · subst j;omega
        · have := u j (by omega);omega
    obtain ⟨b,h,l⟩ := lim T
    exact ⟨b,a.cell,a.face,h,fun p _ hp => (a.visits p hp).trans (lift_eq _ _),l⟩
  · rintro ⟨b,x,h,lo,u,z⟩
    refine ⟨x,h,fun p hp => ?_⟩
    by_cases l : p.1 ≤ b
    · have band : KernelMachine.band p := by
        obtain ⟨a,c,e⟩ := hp
        unfold KernelMachine.band
        unfold lower at e
        repeat' first | split at e | omega
      rw [lift_eq];exact u _ (KernelMachine.inside_strip band l) hp
    rw [(Lift.clear d p (by omega)).1]
    have off (j : Nat) (hj : j < T) : F.place p ≠ (orbit w j).cell := by
      intro he
      apply l
      rw [← invert F p,he]
      exact z j hj
    have none (i : Nat) (hi : i ≤ T) : FreeTurn.count w (F.place p) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => simp only [FreeTurn.count,off i (by omega),↓reduceIte,ih (by omega),Nat.add_zero]
    exact none T (by omega)

/-- This equivalence does not place a time bound on successful searches. -/
theorem finite_criterion (w : Word) (d : Split m) :
    (∃ T F, AlignedWalk w d T F) ↔ Compatible m w ∧ ∃ T F b, FiniteGate w d T F b := by
  simp only [characterisation,finite_gate]

end TurmiteLean.Highways.SingleRight.Second.Atlas.Reachability
