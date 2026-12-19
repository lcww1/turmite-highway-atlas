import CheckPrefix

/-! A finite certificate that every extension of a turn prefix follows
the same competing highway. The finite ray test uses a southward component of drift. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Shield
open Reachability FreeTurn KernelMachine
set_option maxHeartbeats 3000000

variable {D : Cell}
def ray (D : Cell) (p : Cell) (k : Nat) : Cell := (p.1 + k*D.1,p.2 + k*D.2)
def Region (D : Cell) (s : List Cell) (q : Cell) := ∃ p ∈ s, ∃ k, q = ray D p k

theorem region_step {s : List Cell} {q : Cell} (h : Region D s q) : Region D s (shift q D) := by
  obtain ⟨p,hp,k,rfl⟩ := h
  exact ⟨p,hp,k+1,by simp [ray,shift,Int.add_mul];omega⟩

def mass (f : Cell → Nat) : List Cell → Nat
  | [] => 0
  | p::ps => f p + mass f ps

variable {w v : Word} {T P B i k j : Nat} {s : List Cell}
def tape (w : Word) (t : Nat) := fun p => FreeTurn.count w p t
def total (w : Word) (t : Nat) (s : List Cell) := mass (tape w t) s
theorem gain (w : Word) (i : Nat) (h : s.Nodup) :
    total w (i+1) s = total w i s + if (orbit w i).cell ∈ s then 1 else 0 := by
  induction s with
  | nil => simp [total,mass]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have u := ih b
    unfold total at *
    rw [mass,mass,u]
    simp only [tape,FreeTurn.count,List.mem_cons] at *
    by_cases e : p = (orbit w i).cell
    · subst p; simp [a];omega
    · simp [e,Ne.symm e];split <;> omega

theorem gain_bound (w : Word) (T P : Nat) (h : s.Nodup) :
    total w (T+P) s ≤ total w T s + P := by
  induction P with
  | zero => exact Nat.le_refl _
  | succ p ih => rw [← Nat.add_assoc,gain w _ h];split <;> omega

theorem inside (h : s.Nodup) (e : total w (T+P) s = total w T s + P) (l : i < P) :
    (orbit w (T+i)).cell ∈ s := by
  have lo := gain_bound w T i h
  have hi := gain_bound w (T+i+1) (P-i-1) h
  rw [show T+i+1+(P-i-1)=T+P by omega,gain w (T+i) h] at hi
  split at hi <;> first | assumption | omega

structure Sync (D : Cell) (w : Word) (s : List Cell) (a b : Nat) : Prop where
  pos : (orbit w b).cell = shift (orbit w a).cell D
  head : (orbit w b).heading = (orbit w a).heading
  counts : ∀ p, Region D s p → FreeTurn.count w (shift p D) b = FreeTurn.count w p a

theorem Sync.reading (a : Sync D w s i j) (h : Region D s (orbit w i).cell) :
    (orbit w j).read = (orbit w i).read := by
  rw [State.read,State.read,a.pos,symbol,symbol,a.counts _ h]

theorem Sync.advance (a : Sync D w s i j) (h : Region D s (orbit w i).cell) :
    Sync D w s (i+1) (j+1) := by
  have e := a.reading h
  constructor
  · rw [orbit,orbit]
    simp only [step,e,a.pos,a.head]
    generalize Parity.turn _ _ = r
    cases r <;> apply Prod.ext <;> simp [neighbour,shift] <;> omega
  · rw [orbit,orbit]
    simp only [step,e,a.head]
  · intro p hp
    have f : shift p D = shift (orbit w i).cell D ↔ p = (orbit w i).cell := by
      simp [shift,Prod.ext_iff]
    rw [FreeTurn.count,FreeTurn.count,a.counts p hp,a.pos];simp only [f]

theorem repeat_all (h : 0 < P) (nd : s.Nodup)
    (m : total w (T+P) s = total w T s + P) (first : Sync D w s T (T+P))
    (cov : Covers w (T+P) B) (i : Nat) :
    Sync D w s (T+i) (T+i+P) ∧ Region D s (orbit w (T+i)).cell ∧
      FreeTurn.count w (orbit w (T+i)).cell (T+i) < B := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have sync : Sync D w s (T+i) (T+i+P) := by
      cases i with
      | zero => exact first
      | succ j =>
        have a := ih j (by omega)
        rw [← Nat.add_assoc,show T+j+1+P=T+j+P+1 by omega]
        exact a.1.advance a.2.1
    refine ⟨sync,?_⟩
    by_cases l : i < P
    · exact ⟨⟨_,inside nd m l,0,by simp [ray]⟩,cov _ (by omega)⟩
    · have a := ih (i-P) (by omega)
      rw [show T+i=T+(i-P)+P by omega,a.1.pos,a.1.counts _ a.2.1]
      exact ⟨region_step a.2.1,a.2.2⟩

theorem events (h : 0 < P) (nd : s.Nodup)
    (m : total w (T+P) s = total w T s + P) (first : Sync D w s T (T+P))
    (cov : Covers w (T+P) B) :
    Events (fun i => orbit w (T+i)) P D := by
  have a := repeat_all h nd m first cov
  constructor
  · intro i _;dsimp;rw [← Nat.add_assoc];exact (a i).1.pos
  · intro i;rw [← Nat.add_assoc];exact (a i).1.head
  · intro i;rw [← Nat.add_assoc];exact (a i).1.reading (a i).2.1

theorem minimal (drift : D.1 = 2 ∨ D.1 = -4) (hp : 0 < P) (e : Events (fun i => orbit w (T+i)) P D)
    (ne : (orbit w (T+P)).cell ≠ shift (orbit w (T+P/2)).cell
       ((orbit w (T+P/2)).cell.1 - (orbit w T).cell.1,
        (orbit w (T+P/2)).cell.2 - (orbit w T).cell.2)) :
    Highway (fun i => orbit w (T+i)) P D := by
  refine ⟨hp,?_,e,?_⟩
  · intro bad;rw [bad] at drift;cases drift <;> contradiction
  intro t q d pos path
  have f := e.path.extend hp path
  apply Nat.le_of_not_lt;intro lt
  have speed := e.path.speed f
  have casesQ : P = q+q ∨ P = q+q+q+q ∨ 3*P = q+q+q+q := by
    rcases drift with east | west
    · exact Or.inl (small_lag e.path f pos lt 2 (Or.inl east) (by decide)).2
    rw [west] at speed
    have vp : -4 < d.1 := by
      by_cases hz : d.1 ≤ -4
      · have := Int.mul_le_mul_of_nonneg_left hz (show (0:Int) ≤ ↑P by omega)
        omega
      · omega
    have vn : d.1 < 0 := by
      by_cases hz : 0 ≤ d.1
      · have := Int.mul_nonneg (show (0:Int) ≤ ↑P by omega) hz
        omega
      · omega
    have hx : d.1 = -1 ∨ d.1 = -2 ∨ d.1 = -3 := by omega
    rcases hx with h | h | h <;> rw [h] at speed <;> omega
  let X := fun i => orbit w (T+i)
  have halfPeriod : ∃ d', PathFrom X 0 (P/2) d' := by
    rcases casesQ with h | h | h
    · rw [show P/2=q by omega]; exact ⟨d,f⟩
    · refine ⟨shift d d,?_⟩
      intro i _
      rw [show i+P/2=i+q+q by omega]
      change (orbit w (T+(i+q+q))).cell = _
      have a := f (i+q) (by omega)
      have b := f i (by omega)
      dsimp only [X] at *
      rw [a,b]
      simp [shift,Int.add_assoc]
    · refine ⟨(2*d.1-D.1,2*d.2-D.2),?_⟩
      intro i _
      have a := f (i+q) (by omega)
      have b := f i (by omega)
      have c := e.path (i+P/2) (by omega)
      rw [show i+q+q=i+P/2+P by omega] at a
      simp only [X,shift,Prod.ext_iff] at a b c ⊢
      constructor <;> omega
  obtain ⟨d',hh⟩ := halfPeriod
  have a := hh 0 (by omega)
  have b := hh (P/2) (by omega)
  have eq : P/2+P/2=P := by omega
  rw [eq] at b
  simp only [X,Nat.zero_add,Nat.add_zero,shift,Prod.ext_iff] at a b
  apply ne
  apply Prod.ext <;> simp only [shift] <;> omega

/-- The patch has gained P departures. Every forward translate of
each of its cells has the original count one period later. -/
def check (D : Cell) (o P depth : Nat) (s : List Cell) (a b c : Grid) : Bool :=
  let x := Carrier.state o a
  let y := Carrier.state o b
  let z := Carrier.state o c
  decide (D.2 < 0 ∧ s.Nodup ∧ z.cell = shift x.cell D ∧ z.heading = x.heading ∧
    z.cell ≠ shift y.cell (y.cell.1-x.cell.1,y.cell.2-x.cell.2) ∧
    mass z.symbols s = mass x.symbols s + P) &&
  s.all fun p => decide ((ray D p depth).2 - a.y < -(a.below.length : Int) ∧
    (shift (ray D p depth) D).2 - c.y < -(c.below.length : Int)) &&
    (List.range depth).all fun k =>
      decide (z.symbols (shift (ray D p k) D) = x.symbols (ray D p k))

variable {o depth : Nat} {a b c : Grid}

theorem translate (ok : check D o P depth s a b c = true) (p : Cell) (h : Region D s p) :
    (Carrier.state o c).symbols (shift p D) = (Carrier.state o a).symbols p := by
  obtain ⟨q,hq,k,rfl⟩ := h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨l,r⟩,j⟩ := ok.2 q hq
  by_cases e : k < depth
  · exact j k e
  · change dist 0 o c _ = dist 0 o a _
    have f : (ray D q k).2 ≤ (ray D q depth).2 := by
      have x := Int.mul_le_mul_of_nonpos_right (show (depth:Int) ≤ ↑k by omega)
        (show D.2 ≤ 0 from Int.le_of_lt ok.1.1)
      simp only [ray];omega
    rw [Lift.empty_row o c _ (Or.inl (by simp only [shift] at r ⊢;omega)),
        Lift.empty_row o a _ (Or.inl (by omega))]

theorem protect (drift : D.1 = 2 ∨ D.1 = -4) (pos : 0 < P) (size : B < w.turns.length)
    (cap : ∀ p, FreeTurn.count w p (T+P) ≤ B)
    (start : orbit w T = Carrier.state o a)
    (half : orbit w (T+P/2) = Carrier.state o b)
    (last : orbit w (T+P) = Carrier.state o c)
    (ok : check D o P depth s a b c = true)
    (e : Agrees w v B) :
    Highway (fun i => orbit v (T+i)) P D ∧ ∀ t, FreeTurn.count v (orbit v t).cell t < B := by
  have cov := Balance.covered cap
  have matchAt (i : Nat) (hi : i ≤ T+P) := same_history
    (T:=i) (fun j hj => cov j (by omega)) e
  have vcover : Covers v (T+P) B := by
    intro j hj
    obtain ⟨eq,_,t⟩ := matchAt j (by omega)
    rw [← eq,← t];exact cov j hj
  have counts (i : Nat) (hi : i ≤ T+P) : tape v i = (orbit w i).symbols := by
    funext p
    have bound : FreeTurn.count w p i ≤ B := by
      have aux (k : Nat) : FreeTurn.count w p i ≤ FreeTurn.count w p (i+k) := by
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => rw [← Nat.add_assoc,FreeTurn.count];omega
      have r := aux (T+P-i)
      rw [show i+(T+P-i)=T+P by omega] at r
      exact Nat.le_trans r (cap p)
    rw [symbol,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound size)]
    exact ((matchAt i hi).2.2 p).symm
  have firstG := counts T (by omega)
  have lastG := counts (T+P) (by omega)
  rw [start] at firstG
  rw [last] at lastG
  have base := matchAt T (by omega)
  have mid := matchAt (T+P/2) (by omega)
  have top := matchAt (T+P) (by omega)
  have obs := ok
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at obs
  obtain ⟨_,nd,cell,head,diff,sum⟩ := obs.1
  have first : Sync D v s T (T+P) := by
    constructor
    · rw [← top.1,← base.1,start,last];exact cell
    · rw [← top.2.1,← base.2.1,start,last];exact head
    · intro p hp
      change tape v (T+P) _ = tape v T _
      rw [firstG,lastG]
      exact translate ok p hp
  have m : total v (T+P) s = total v T s + P := by
    rw [total,total,firstG,lastG];exact sum
  refine ⟨minimal drift pos (events pos nd m first vcover) ?_,?_⟩
  · rw [← top.1,← mid.1,← base.1,start,half,last]
    exact diff
  · intro t
    by_cases g : t < T
    · exact vcover t (by omega)
    · have tail := (repeat_all pos nd m first vcover (t-T)).2.2
      rw [show T+(t-T)=t by omega] at tail
      exact tail

theorem excludes {Q : Nat} (a : Highway (fun i => orbit v (T+i)) P D)
    (diff : ∀ z : Int, (P:Int)*z ≠ Q*D.1) (t : Nat) (d : Cell) :
    ¬ PathFrom (orbit v) t Q d := by
  intro h
  have b : PathFrom (fun i => orbit v (T+i)) t Q d := by
    intro i hi
    dsimp;rw [← Nat.add_assoc];exact h _ (by omega)
  exact diff d.1 (a.events.path.speed (a.events.path.extend a.positive b))

#print axioms protect
#print axioms excludes
end TurmiteLean.Highways.SingleRight.Second.Atlas.Shield
