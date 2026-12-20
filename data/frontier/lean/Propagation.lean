import Physical

/-!
A finite entrance certificate for literal turn words.
The panel arithmetic follows the short-sweep exit proof. Translation is
adapted from the EastHighways proof to starts on arbitrary tapes.
All coordinates and displacements are physical, including negative drift.
-/
namespace TurmiteLean.Highways.Frontier

def shift (d : Cell) (k : Nat) (c : Cell) : Cell :=
  (c.1 + (k:Int)*d.1, c.2 + (k:Int)*d.2)
@[simp] theorem shift_zero (d c : Cell) : shift d 0 c = c := by simp [shift]
theorem next_shift (d : Cell) (k : Nat) (c : Cell) :
    shift d 1 (shift d k c)=shift d (k+1) c := by
  apply Prod.ext <;> simp [shift,Int.add_mul] <;> omega

def translate (d : Cell) (k : Nat) (v : Reading) : Reading :=
  { v with cell := shift d k v.cell }
def runFrom (w : Word) (a : State) : Nat → State
  | 0 => a
  | n+1 => step w (runFrom w a n)
theorem run_add (w : Word) (a : State) (m n : Nat) :
    runFrom w (runFrom w a m) n = runFrom w a (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step w) ih
theorem run_orbit (w : Word) (t n : Nat) :
    runFrom w (orbit w t) n = orbit w (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step w) ih

structure Matches (region : Cell → Prop) (d : Cell) (k : Nat) (s a : State) : Prop where
  cell : s.cell=shift d k a.cell
  heading : s.heading=a.heading
  field : ∀ c,region c → s.symbols (shift d k c)=a.symbols c

theorem shift_comp (d c : Cell) (k : Nat) : shift d k (shift d 1 c)=shift d (k+1) c := by
  apply Prod.ext <;> simp [shift,Int.add_mul] <;> omega

theorem step_matches {R d k s a} (w : Word) (h : Matches R d k s a) (readable : R a.cell) :
    Matches R d k (step w s) (step w a) := by
  have read : s.read=a.read := by simpa [State.read,h.cell] using h.field a.cell readable
  have mov (dir : Side) : neighbour (shift d k a.cell) dir=shift d k (neighbour a.cell dir) := by
    cases dir <;> apply Prod.ext <;> simp [shift,neighbour] <;> omega
  refine ⟨by simp only [step,read,h.heading,h.cell,mov],by simp only [step,read,h.heading],?_⟩
  intro c hc
  have inj : shift d k c=s.cell ↔ c=a.cell := by rw [h.cell];simp [shift,Prod.ext_iff]
  simp only [step,inj,read,h.field c hc]

theorem walk_matches {R d k s a} (w : Word) (h : Matches R d k s a) (n : Nat)
    (inside : ∀ j,j<n → R (runFrom w a j).cell) :
    Matches R d k (runFrom w s n) (runFrom w a n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have next:=step_matches w (ih (fun j hj=>inside j (by omega))) (inside n (by omega))
    simpa only [runFrom] using next

theorem propagate {w : Word} {origin : State} {p : Nat} {d : Cell} {R : Cell → Prop} {a : State}
    (start : Matches R d 0 origin a)
    (forward : ∀ z,R z → R (shift d 1 z))
    (inside : ∀ j,j<p → R (runFrom w a j).cell)
    (reset : Matches R d 1 (runFrom w a p) a) :
    ∀ k j,j≤p → Matches R d k (runFrom w origin (p*k+j)) (runFrom w a j) := by
  have boundary (k : Nat) : Matches R d k (runFrom w origin (p*k)) a := by
    induction k with
    | zero => simpa [runFrom] using start
    | succ k ih =>
      have h:=walk_matches w ih p inside
      rw [run_add] at h
      rw [Nat.mul_succ]
      refine ⟨by rw [h.cell,reset.cell,shift_comp],h.heading.trans reset.heading,?_⟩
      intro c hc
      rw [←shift_comp,h.field _ (forward c hc),reset.field _ hc]
  intro k j hj
  simpa only [run_add] using walk_matches w (boundary k) j (fun i hi=>inside i (by omega))

theorem matches_observe {R d k s a} (h : Matches R d k s a) (inside:R a.cell) :
    s.observe=translate d k a.observe := by
  have read : s.read=a.read := by simpa only [State.read,h.cell] using h.field a.cell inside
  simp [State.observe,translate,h.cell,h.heading,read]

structure Panel where
  west : Int
  south : Int
  width : Nat
  height : Nat

namespace Panel
variable (c : Panel)
def Inside (z : Cell) := c.west≤z.1 ∧ z.1<c.west+c.width ∧ c.south≤z.2 ∧ z.2<c.south+c.height
instance (z : Cell) : Decidable (c.Inside z) := by unfold Inside; infer_instance

def slot (z : Cell) := (z.1-c.west).toNat+c.width*(z.2-c.south).toNat

theorem separate {z y : Cell} (hz : c.Inside z) (hy : c.Inside y) (e : c.slot z=c.slot y) :
    z=y := by
  unfold Inside at hz hy
  unfold slot at e
  have left : (z.1-c.west).toNat<c.width := by omega
  have right : (y.1-c.west).toNat<c.width := by omega
  have dx := congrArg (fun a : Nat => a%c.width) e
  have dy := congrArg (fun a : Nat => a/c.width) e
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at dx
  have pos : 0 < c.width := by omega
  simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt left,Nat.div_eq_of_lt right] at dy
  exact Prod.ext (by omega) (by omega)

def cells : List Cell :=
  (List.range c.height).flatMap fun (j : Nat) => (List.range c.width).map fun (i : Nat) =>
    (c.west+i,c.south+j)

theorem covers {z : Cell} (h : c.Inside z) : z∈c.cells := by
  unfold cells
  apply List.mem_flatMap.mpr
  unfold Inside at h
  refine ⟨(z.2-c.south).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨(z.1-c.west).toNat,List.mem_range.mpr (by omega),Prod.ext (by simp;omega) (by simp;omega)⟩

def digit (code i : Nat) := (code / 256^i)%256

theorem digit_bump (code i j : Nat) (h : digit code i < 255) :
    digit (code+256^i) j=if j=i then digit code i+1 else digit code j := by
  unfold digit at *
  induction i generalizing j code with
  | zero =>
    cases j with
    | zero => simp;omega
    | succ j =>
      simp only [Nat.pow_zero,Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.succ_ne_zero,ite_false] at *
      rw [show (code+1)/256=code/256 by simp at h;omega]
  | succ i ih =>
    rw [Nat.pow_succ',←Nat.div_div_eq_div_mul] at h
    cases j with
    | zero => simp [Nat.pow_succ']
    | succ j =>
      simp only [Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.succ.injEq]
      rw [Nat.add_mul_div_left _ _ (by omega),ih _ _ h]


end Panel
structure Zone where
  frame : Panel
  mask : Nat
  word : Word
  drift : Cell

structure Packed where
  cell : Cell
  face : Side
  code : Nat
  deriving DecidableEq

namespace Zone
variable (b : Zone)

def flag (z : Cell) : Prop :=
  b.frame.Inside z ∧ (b.mask/2^(b.frame.slot z))%2=1
instance (z : Cell) : Decidable (b.flag z) := by unfold flag;infer_instance

def Scope (y : Cell) : Prop := ∃ z k,b.flag z ∧ y=shift b.drift k z
theorem use {z : Cell} (h : b.flag z) : b.Scope z := ⟨z,0,h,(shift_zero _ _).symm⟩

theorem closed (y : Cell) (h : b.Scope y) : b.Scope (shift b.drift 1 y) := by
  obtain ⟨z,k,h,rfl⟩:=h
  exact ⟨z,k+1,h,next_shift b.drift k z⟩

def raw (p : Packed) (z : Cell) :=
  if b.frame.Inside z then Panel.digit p.code (b.frame.slot z) else 0


def expand (p : Packed) : State :=
  ⟨p.cell,p.face,fun z => b.raw p z % b.word.turns.length⟩
def bump (p : Packed) : Packed :=
  let i:=b.frame.slot p.cell
  let c:=Panel.digit p.code i
  let d:=Parity.turn (b.word.turns[c%b.word.turns.length]?.getD .left) p.face
  ⟨neighbour p.cell d,d,p.code+256^i⟩

def safe (p : Packed) : Prop :=
  b.flag p.cell ∧ Panel.digit p.code (b.frame.slot p.cell)<255
instance (p : Packed) : Decidable (b.safe p) := by unfold safe;infer_instance

theorem read {p : Packed} (h : b.safe p) :
    b.raw p p.cell=Panel.digit p.code (b.frame.slot p.cell) := by
  simp [raw,h.1.1]

theorem bump_raw {p : Packed} (h : b.safe p) (z : Cell) :
    b.raw (b.bump p) z=if z=p.cell then b.raw p p.cell+1 else b.raw p z := by
  by_cases inside : b.frame.Inside z
  · have iff : b.frame.slot z=b.frame.slot p.cell ↔ z=p.cell :=
      ⟨b.frame.separate inside h.1.1,fun e=>e ▸ rfl⟩
    simp only [raw,bump,ite_eq_left inside,ite_eq_left h.1.1,Panel.digit_bump _ _ _ h.2,iff]
  · have ne : z≠p.cell := by intro e;subst z;exact inside h.1.1
    simp [raw,inside,ne]


theorem bump_ok {p : Packed} (h : b.safe p) :
    b.expand (b.bump p)=step b.word (b.expand p) := by
  have e : (fun z => b.raw (b.bump p) z % b.word.turns.length) =
      fun z => if z=p.cell then ((b.raw p p.cell % b.word.turns.length)+1)%b.word.turns.length
        else b.raw p z%b.word.turns.length := by
    funext z
    rw [b.bump_raw h]
    split <;> simp [Nat.mod_add_mod]
  simp only [expand,e,step,State.read]
  simp only [bump,b.read h]

def replay : Nat → Packed → Option Packed
  | 0,p => some p
  | n+1,p => if b.safe p then replay n (b.bump p) else none

structure Leg (p q : Packed) (n : Nat) : Prop where
  destination : runFrom b.word (b.expand p) n=b.expand q
  zone : ∀ i, i<n → b.Scope (runFrom b.word (b.expand p) i).cell

variable {b} {p q r : Packed} {n m : Nat}

theorem leg (ok : b.replay n p=some q) : b.Leg p q n := by
  induction n generalizing p with
  | zero =>
    simp [replay] at ok
    subst q
    exact ⟨rfl, fun _ h => by omega⟩
  | succ n ih =>
    rw [replay] at ok
    split at ok <;> try contradiction
    rename_i safe
    have h:=ih ok
    have eq:=b.bump_ok safe
    have split1 (j : Nat) : runFrom b.word (b.expand p) (j+1)=runFrom b.word (b.expand (b.bump p)) j := by
      rw [Nat.add_comm,←run_add,eq]
      rfl
    refine ⟨by rw [split1,h.destination],?_⟩
    intro i hi
    cases i with
    | zero => exact b.use safe.1
    | succ i => rw [split1];exact h.zone i (by omega)

theorem Leg.append (a : b.Leg p q n) (c : b.Leg q r m) : b.Leg p r (n+m) := by
  refine ⟨by rw [←run_add,a.destination,c.destination],?_⟩
  intro i hi
  by_cases small : i<n
  · exact a.zone _ small
  · rw [show i=n+(i-n) by omega, ←run_add, a.destination]
    exact c.zone _ (by omega)

variable (b)
def Past (z : Cell) : Prop :=
  (0 < b.drift.1 ∧ b.frame.west+b.frame.width≤z.1) ∨
  (b.drift.1 < 0 ∧ z.1<b.frame.west) ∨
  (0 < b.drift.2 ∧ b.frame.south+b.frame.height≤z.2) ∨
  (b.drift.2 < 0 ∧ z.2<b.frame.south)
instance (z : Cell) : Decidable (b.Past z) := by unfold Past;infer_instance
theorem beyond {z : Cell} (h : b.Past z) : b.Past (shift b.drift 1 z) := by
  simp [Past,shift] at *
  omega
theorem absent (p : Packed) {z : Cell} (h : b.Past z) : b.raw p z=0 := by
  have off : ¬ b.frame.Inside z := by
    unfold Panel.Inside
    unfold Past at h
    omega
  simp [raw,off]
def test (p q : Packed) (z : Cell) : Bool :=
  if b.flag z then
    decide (b.flag (shift b.drift 1 z) ∨ b.Past (shift b.drift 1 z)) &&
    decide (b.raw p z % b.word.turns.length=b.raw q (shift b.drift 1 z) % b.word.turns.length)
  else true
def checked (p q : Packed) := b.frame.cells.all (b.test p q)
variable {b}
theorem test_ok (ok : b.checked p q=true) {z : Cell} (active : b.flag z) :
    (b.flag (shift b.drift 1 z) ∨ b.Past (shift b.drift 1 z)) ∧
    b.raw p z % b.word.turns.length=b.raw q (shift b.drift 1 z) % b.word.turns.length := by
  have localStep:=List.all_eq_true.mp ok z (b.frame.covers active.1)
  simpa only [test,active,ite_true,Bool.and_eq_true,decide_eq_true_eq] using localStep
theorem reach (ok : b.checked p q=true) {z : Cell} (h : b.Scope z) :
    b.flag z ∨ b.Past z := by
  obtain ⟨x,k,here,rfl⟩:=h
  induction k with
  | zero => simp [here]
  | succ k ih =>
    rw [←next_shift]
    exact ih.elim (fun hz => (test_ok ok hz).1) (fun hz => Or.inr (b.beyond hz))

def Entry (b : Zone) (p : Packed) (s : State) := Matches b.Scope b.drift 0 s (b.expand p)
def Tail (b : Zone) (n : Nat) (s : State) : Prop :=
  0<n ∧ b.drift≠(0,0) ∧ ∀ k j, j<n →
    (runFrom b.word s (n*k+j)).observe=translate b.drift k (runFrom b.word s j).observe

theorem certify (leg : b.Leg p q n) (ok : b.checked p q=true)
    (loc : q.cell=shift b.drift 1 p.cell) (dir : q.face=p.face)
    (pos : 0<n) (moving : b.drift≠(0,0))
    {s : State} (hit : b.Entry p s) : b.Tail n s := by
  have reset : Matches b.Scope b.drift 1 (runFrom b.word (b.expand p) n) (b.expand p) := by
    rw [leg.destination]
    refine ⟨loc,dir,?_⟩
    intro z hz
    rcases reach ok hz with active|past
    · exact (test_ok ok active).2.symm
    · simp only [expand,b.absent _ past,b.absent _ (b.beyond past)]
  refine ⟨pos,moving,?_⟩
  intro k j hj
  have all:=propagate hit b.closed leg.zone reset
  have e:=matches_observe (all k j (by omega)) (leg.zone _ hj)
  have base:=matches_observe (all 0 j (by omega)) (leg.zone _ hj)
  simp [translate] at base
  rw [base]
  exact e

theorem prepared (b : Zone) (p : Packed) : b.Entry p (b.expand p) :=
  ⟨by simp, rfl, fun z _ => by simp⟩

theorem fromBlank {t : Nat} (all : ∀ s, b.Entry p s → b.Tail n s)
    (hit : b.Entry p (orbit b.word t)) :
    ∀ k j, j<n → (orbit b.word (t+n*k+j)).observe =
      translate b.drift k (orbit b.word (t+j)).observe := by
  intro k j hj
  simpa only [run_orbit,Nat.add_assoc] using (all _ hit).2.2 k j hj

end Zone
end TurmiteLean.Highways.Frontier
#print axioms TurmiteLean.Highways.Frontier.Zone.certify
