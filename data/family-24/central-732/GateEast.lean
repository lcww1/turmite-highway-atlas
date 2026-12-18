import Limits

/-! Necessary exterior history for the high G count. T+1 is the clock
of the last arrival at H. K is its southern neighbour, immediately
east of the predecessor of G. All orientations are allowed. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
open FreeTurn
variable {w : Word} {m T : Nat} {p : Cell} {s : Side}
local notation "L" => Parity.turnLeft
local notation "R" => Parity.turnRight
set_option maxHeartbeats 5000000

private theorem parityStep (a b : Nat) (s h : Side) (r : Rotor)
    (u : h = s ∨ h = L (L s)) :
    (a + (if h = s then 1 else 0) + (b + if Parity.turn r h = L s then 1 else 0)) % 2 =
    (a+b+(if r = .right then 1 else 0))%2 := by
  rcases u with e | e <;> rw [e] <;> cases s <;> cases r <;>
    simp [Parity.turn,Parity.turnLeft,Parity.turnRight] <;> omega

private theorem parityCount (c : Lift.Compatible m w) (a : axis w p s T)
    (b : FreeTurn.count w p T ≤ 2*m+3) :
    (arrivals w p s T + out w p (L s) T)%2 =
      if m < FreeTurn.count w p T ∧ FreeTurn.count w p T ≤ 2*m+2 then 1 else 0 := by
  induction T with
  | zero => simp [arrivals,out,FreeTurn.count]
  | succ i ih =>
    rw [FreeTurn.count] at b
    have u := ih (fun j h => a j (by omega)) (by omega)
    rw [arrivals,out,FreeTurn.count]
    by_cases e : p = (orbit w i).cell
    · rw [ite_eq_left e] at b
      have v := c (FreeTurn.count w p i) (by omega)
      rw [turn_rule] at v
      have h : (orbit w (i+1)).heading =
          Parity.turn (w.turns[FreeTurn.count w p i % w.turns.length]?.getD .left) (orbit w i).heading := by
        simp only [orbit,step,State.read,← e,symbol]
      simp only [h,ite_eq_left e,and_iff_right e]
      rw [parityStep _ _ _ _ _ (a i (by omega) e),v]
      have z : FreeTurn.count w p i % (m+2) = m ↔
          FreeTurn.count w p i = m ∨ FreeTurn.count w p i = 2*m+2 := by
        by_cases k : FreeTurn.count w p i < m+2
        · rw [Nat.mod_eq_of_lt k];omega
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      split at u <;> split <;> simp <;> (repeat' split) <;> omega
    · simpa only [e,false_and,↓reduceIte,Nat.add_zero] using u

theorem highFlow (c : Lift.Compatible m w) (a : axis w p s T)
    (south : arrivals w p s T = m+1) (high : out w p (R s) T = m+3) :
    2*m+4 ≤ FreeTurn.count w p T ∧ m+1 ≤ out w p (L s) T := by
  have z := excess c a (by omega) (by omega)
  have y := account a
  by_cases b : FreeTurn.count w p T ≤ 2*m+3
  · have u := parityCount c a b
    split at u <;> omega
  · omega

private theorem reaches (w : Word) (p : Cell) (s : Side) (T : Nat) :
    out w p s T ≤ arrivals w (neighbour p s) s (T+1) := by
  induction T with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [out,arrivals]
    split
    · next h =>
      have b : neighbour p s = (orbit w (i+1)).cell := by rw [h.1,← h.2];rfl
      rw [ite_eq_left ⟨b,h.2⟩];omega
    · omega

private theorem missed (w : Word) (p : Cell) (s : Side) (T : Nat) :
    arrivals w p s T ≤ FreeTurn.count w p T ∧
    (∀ j < T, p = (orbit w j).cell → (orbit w j).heading ≠ s →
        arrivals w p s T < FreeTurn.count w p T) := by
  induction T with
  | zero => simp [arrivals,FreeTurn.count]
  | succ i ih =>
    rw [arrivals,FreeTurn.count]
    have k := ih.1
    constructor
    · split <;> split <;> simp_all <;> omega
    · intro j hj e v
      by_cases z : j=i
      · subst j
        rw [ite_eq_left e,ite_eq_right (fun h => v h.2)];omega
      have l := ih.2 j (by omega) e v
      by_cases d : p = (orbit w i).cell
      · rw [ite_eq_left d];split <;> omega
      · simp [d,l]

private theorem initial (c : Lift.Compatible m w)
    (f : ∀ i < T, p = (orbit w i).cell → FreeTurn.count w p i < m →
      (orbit w i).heading = s) :
    min m (FreeTurn.count w p T) ≤ out w p (L s) T := by
  induction T with
  | zero => simp [FreeTurn.count]
  | succ i ih =>
    have z := ih (fun j h => f j (by omega))
    rw [FreeTurn.count,out]
    by_cases e : p = (orbit w i).cell
    · rw [ite_eq_left e]
      by_cases y : FreeTurn.count w p i < m
      · have v := c (FreeTurn.count w p i) (by omega)
        rw [turn_rule,Nat.mod_eq_of_lt (show FreeTurn.count w p i < m+2 by omega),ite_eq_right (by omega)] at v
        have q : (orbit w (i+1)).heading = L s := by
          change Parity.turn (w.turns[(orbit w i).read]?.getD .left) (orbit w i).heading = _
          rw [State.read,← e,symbol,v,f i (by omega) e y];rfl
        rw [ite_eq_left ⟨e,q⟩];omega
      split <;> omega
    · simp [e,z]

/-- In the local frame p is (1,-4), s is south, k is (2,-4).
A high G count forces a westbound arrival in the first m visits to k,
strictly before the last step to H. -/
theorem earlyWest {k : Cell} (loc : k = neighbour p (L s))
    (c : Lift.Compatible m w) (a : axis w p s (T+1)) (b : axis w k (L s) (T+1))
    (south : arrivals w p s (T+1) = m+1) (high : out w p (R s) (T+1) = m+3)
    (last : k = (orbit w T).cell) (face : (orbit w (T+1)).heading = L (L s))
    (north : out w k (L (L s)) (T+1) = m) :
    2*m+4 ≤ FreeTurn.count w p (T+1) ∧ m+2 ≤ FreeTurn.count w k (T+1) ∧
    ∃ i < T, k = (orbit w i).cell ∧ FreeTurn.count w k i < m ∧
      (orbit w i).heading = R s := by
  obtain ⟨u,v⟩ := highFlow c a south high
  have z := reaches w p (L s) T
  rw [← loc] at z
  have diff : (orbit w (T+1)).heading ≠ L s := by rw [face];cases s <;> decide
  rw [out,ite_eq_right (fun h => diff h.2)] at v
  have r := missed w k (L s) (T+1)
  have l := r.1
  have e : m ≤ FreeTurn.count w k T := by rw [FreeTurn.count,ite_eq_left last] at l;omega
  rw [out,ite_eq_left ⟨last,face⟩] at north
  have x : ∃ i < T, k = (orbit w i).cell ∧ FreeTurn.count w k i < m ∧
      (orbit w i).heading ≠ L s := by
    apply Classical.byContradiction
    intro h
    have q := initial (T:=T) (p:=k) (s:=L s) c (by
      intro i hi d j
      exact Classical.byContradiction (fun y => h ⟨i,hi,d,j,y⟩))
    omega
  obtain ⟨i,hi,d,j,y⟩ := x
  have t := r.2 i (by omega) d y
  refine ⟨u,by omega,i,hi,d,j,?_⟩
  have g := (b i (by omega) d).resolve_left y
  rw [g];cases s <;> rfl

#print axioms highFlow
#print axioms earlyWest
end TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
