import TurmiteLean.Reachability

/-! A verifiable bound on every prefix read from the final grid alone.
Clip every colour to B. The sum over any finite rectangle is at most the
clock, with at least one unit of slack for each departure at a specified
cell beyond B. Equality certifies the prefix bound without replaying a
second machine or assuming that there was no colour wrap. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Balance
open Reachability FreeTurn Lift KernelMachine

structure Box where
  x : Int
  y : Int
  width : Nat
  height : Nat

def line (x : Int) (f : Int → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => line x f k + f (x+k)

def total (b : Box) (f : Cell → Nat) : Nat :=
  line b.y (fun y => line b.x (fun x => f (x,y)) b.width) b.height

theorem linear (x : Int) (f g : Int → Nat) (k : Nat) :
    line x (fun z => f z + g z) k = line x f k + line x g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [line, ih]; omega

theorem mono (x : Int) {f g : Int → Nat} (k : Nat) (a : ∀ z, f z ≤ g z) :
    line x f k ≤ line x g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [line]; exact Nat.add_le_add ih (a _)

theorem linear2 (b : Box) (f g : Cell → Nat) :
    total b (fun z => f z + g z) = total b f + total b g := by
  simp only [total, linear]

theorem mono2 (b : Box) {f g : Cell → Nat} (a : ∀ z, f z ≤ g z) :
    total b f ≤ total b g :=
  mono _ _ (fun y => mono _ _ (fun x => a (x,y)))

theorem point (x i : Int) (k q : Nat) :
    line x (fun t => if t = i then q else 0) k =
      if x ≤ i ∧ i < x+k then q else 0 := by
  induction k with
  | zero => simp [line];omega
  | succ k ih =>
    rw [line,ih]
    repeat' first | split | omega

theorem point2 (b : Box) (p : Cell) : total b (fun z => if z = p then 1 else 0) ≤ 1 := by
  have e (x y : Int) : (if (x,y) = p then 1 else 0 : Nat) =
      if x = p.1 then (if y = p.2 then 1 else 0) else 0 := by
    by_cases h : x = p.1 <;> simp [Prod.ext_iff,h]
  unfold total
  simp only [e,point]
  apply Nat.le_trans (m:=line b.y (fun y => if y = p.2 then 1 else 0) b.height)
  · apply mono; intro y; split <;> omega
  · rw [point]; split <;> omega

theorem zero (b : Box) : total b (fun _ => 0) = 0 := by
  have e := linear2 b (fun _ => 0) (fun _ => 0)
  simp only [Nat.add_zero] at e
  omega

variable {w : Word} {T B m : Nat} {F : Frame} {d : Split m}

def clipped (w : Word) (B t : Nat) (p : Cell) := min (FreeTurn.count w p t) B

theorem slack (b : Box) (w : Word) (B T : Nat) (p : Cell) :
    total b (clipped w B T) + (FreeTurn.count w p T - B) ≤ T := by
  induction T with
  | zero => exact (show total b (fun _ => 0) + (0-B) ≤ 0 by rw [zero];omega)
  | succ t ih =>
    let u := (orbit w t).cell
    by_cases sat : B ≤ FreeTurn.count w u t
    · have eq : clipped w B (t+1) = clipped w B t := by
        funext z
        simp only [clipped,FreeTurn.count]
        by_cases h : z = u
        · subst z;omega
        · rw [ite_eq_right h]
          simp
      rw [eq, FreeTurn.count]; split <;> omega
    · have le : total b (clipped w B (t+1)) ≤
          total b (fun z => clipped w B t z + if z = u then 1 else 0) := by
        apply mono2; intro z
        simp only [clipped,FreeTurn.count]
        unfold u
        split <;> omega
      rw [linear2 b (clipped w B t) (fun z => if z = u then 1 else 0)] at le
      have bound := point2 b u
      rw [FreeTurn.count]
      by_cases e : p = u
      · subst p;rw [ite_eq_left (show u = (orbit w t).cell from rfl)];omega
      · rw [ite_eq_right e];omega

theorem cap_read (b : Box)
    (full : total b (fun p => min ((orbit w T).symbols p) B) = T) :
    ∀ p, FreeTurn.count w p T ≤ B := by
  have le : total b (fun p => min ((orbit w T).symbols p) B) ≤ total b (clipped w B T) := by
    apply mono2
    intro p
    rw [symbol]
    unfold clipped
    have := Nat.mod_le (FreeTurn.count w p T) w.turns.length
    omega
  intro p
  have u := slack b w B T p
  omega

theorem covered (h : ∀ p, FreeTurn.count w p T ≤ B) : Covers w T B := by
  intro j hj
  let p := (orbit w j).cell
  have mon (t : Nat) (a : j < t) : FreeTurn.count w p j < FreeTurn.count w p t := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [FreeTurn.count]
      by_cases e : t = j
      · subst t;rw [ite_eq_left (show p = (orbit w j).cell from rfl)];omega
      · have := ih (by omega);omega
  exact Nat.lt_of_lt_of_le (mon T hj) (h p)

theorem raw (a : Lift.Entry w T F d) (h : ∀ p, FreeTurn.count w p T ≤ B)
    (k : limit m ≤ B) (l : B < w.turns.length) : RawEntry w d T F := by
  refine ⟨a.1,a.2.1,?_⟩
  intro p hp
  have e := (a.2.2 p hp).1
  have lo : prior d p ≤ limit m := cap d p 0
  rw [symbol,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (h _) l),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans lo k) l)] at e
  exact e

def test (b : Box) (B o T : Nat) (z : Grid) : Bool :=
  decide (z.clock = T ∧ total b (fun p => min (dist 0 o z p) B) = T)

theorem measured {n t o i : Nat} {z : Grid} {b : Box}
    (l : Carrier.Law w n t) (ch : Carrier.Chain n t i (start o) z)
    (ok : test b B o T (Carrier.stop n t z) = true) : ∀ p, FreeTurn.count w p T ≤ B := by
  simp only [test,decide_eq_true_eq] at ok
  apply cap_read b
  have e := Carrier.from_blank l ch
  rw [ok.1] at e
  rw [e]
  exact ok.2

theorem construct (a : Lift.Entry w T F d) (c : Compatible m w) (h : ∀ p, FreeTurn.count w p T ≤ B)
    (k : limit m ≤ B) (l : B < w.turns.length) (pos : 0 < B) (M : Nat) (lo : 2*B ≤ M) :
    let v := pad w B (M-2*B) pos
    v.turns.length = M ∧ Primitive v ∧ AlignedWalk v d T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period m) (twice F.unit) := by
  have ⟨a',c'⟩ := extend (raw a h k l) c k (covered h) (pad_agrees w (M-2*B) pos)
  exact ⟨by rw [pad_len];omega, primitive c k _ pos, Reachability.realised a'.lift c', carried a'.lift c'⟩

theorem build (a : Lift.Entry w T F d) (c : Compatible m w) (h : ∀ p, FreeTurn.count w p T ≤ B)
    (k : limit m ≤ B) (l : B < w.turns.length) (r : Nat) :
    ∃ v : Word, v.turns.length = 2*B+r ∧ Primitive v ∧
       AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) (Lift.period m) (twice F.unit) := by
  rw [show 2*B+r = B+(B+r) by omega]
  exact family (raw a h k l) c k (covered h) r

end TurmiteLean.Highways.SingleRight.Second.Atlas.Balance
