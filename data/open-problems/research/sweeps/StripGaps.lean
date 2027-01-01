import Strip
import Windows

/-! A single outbound passage of each width suffices. Its later fate is irrelevant. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Strip
open Memory Velocity
variable {w : Word} {s : State}

theorem restart (w : Word) (s : State) (a k : Nat) :
    walk w s (a+k) = walk w (walk w s a) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step w) ih

def Contact (w : Word) (s : State) (n : Nat) :=
  ∃ (a : Nat) (q : Bool) (x y : Int),
    Pose .out q x y (walk w s a) ∧
    ∀ i ≤ n, before .out (walk w s a) (loc .out x i) y

theorem contacts_force_plateaux (rule : Rule w) (both : Mixed w)
    (valid : Valid w s) (paint : Painted s) (hits : ∀ n, Contact w s n) :
    LongPlateaux w s := by
  apply (plateaux_iff_memory both valid paint).mpr
  rintro ⟨D,N,short⟩
  let n := D+N+1
  obtain ⟨a,q,x,y,pose,cols⟩ := hits n
  obtain ⟨arr,_,frame,zone⟩ := passage rule n pose (fun i hi => cols i (by omega))
  let v := walk w (walk w s a) (2*n)
  have outside : ¬ Zone .out x y n v.cell := by
    rintro ⟨i,hi,h⟩
    have e : v.cell = _ := arr.1
    have eq := h.1
    rw [e] at eq
    simp [loc,dx] at eq
    omega
  apply short (a+2*n) (by unfold n; omega)
  constructor
  · unfold old
    rw [restart]
    change v.symbols v.cell ≠ 0
    have eq : v.symbols v.cell = _ := frame _ outside
    have pos : v.cell = _ := arr.1
    rw [eq,pos]
    have col : Colours (walk w s a) (loc .out x n) y 4 5 8 := cols n (by omega)
    cases flip q n
    · exact col.2.2.trans_ne (by decide)
    · exact col.2.1.trans_ne (by decide)
  · intro j hj hnear ej
    have ja : a ≤ j := by unfold n at *; omega
    apply outside
    have hz := zone (j-a) (by omega)
    unfold pos at hz ej
    rw [← restart, Nat.add_sub_of_le ja, ej, restart] at hz
    exact hz

#print axioms contacts_force_plateaux
end TurmiteLean.Highways.Strip
