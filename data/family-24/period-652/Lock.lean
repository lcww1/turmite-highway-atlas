import Supply

/-! A completed short target cannot be adjusted into a different one
in the same frame. The initial head can be anywhere. Exterior moves
are unrestricted. The earlier time need not be an entrance. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

variable {d e : Split m} {w : Word} {F : Frame} {i t T : Nat}

def Template (w : Word) (F : Frame) (d : Split m) (t : Nat) :=
  ∀ x, zone x → FreeTurn.count w (F.place x) t + debit d x = Peel.reduced m x

def patch (x : Cell) := square (-4) (-3) x ∨ square (-2) (-5) x ∨ square 2 (-3) x
instance (x : Cell) : Decidable (patch x) := by unfold patch; infer_instance

private theorem between (x : Cell) (k : Nat) (he : e.c < m)
    (a : Peel.reduced m x ≤ k + debit e x)
    (b : k + debit d x < Peel.reduced m x) :
    patch x ∧ room m .left (k+1) := by
  have v : patch x := by
    apply Classical.byContradiction
    intro h
    unfold patch at h
    have ha : ¬square (-4) (-3) x := fun l => h (.inl l)
    have hb : ¬square (-2) (-5) x := fun l => h (.inr (.inl l))
    have hc : ¬square 2 (-3) x := fun l => h (.inr (.inr l))
    have eq : debit d x = debit e x := by simp [debit,ha,hb,hc]
    omega
  refine ⟨v,?_⟩
  have h1 := e.aa
  have h2 := e.bb
  have h3 := e.cc
  obtain ⟨x,y⟩ := x
  simp only [patch,square] at v
  rcases v with z | z | z <;>
    rcases z with ⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [Peel.reduced,debit,square] at a b <;>
    apply Peel.avoid <;> (try unfold limit) <;> omega

theorem growing (w : Word) (x : Cell) (h : i ≤ t) :
    FreeTurn.count w x i ≤ FreeTurn.count w x t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [FreeTurn.count]; omega

abbrev Lstep (p : Pose) := Peel.forward p .left
def stayIn (p : Pose) := zone p.1 ∧ p ≠ ((2,-3),.north)
instance (p : Pose) : Decidable (stayIn p) := by unfold stayIn; infer_instance

def caught (p : Pose) := stayIn p ∧
    (¬patch p.1 ∨ (stayIn (Lstep p) ∧
     (¬patch (Lstep p).1 ∨ (stayIn (Lstep (Lstep p)) ∧ stayIn (Lstep (Lstep (Lstep p)))))))
instance (p : Pose) : Decidable (caught p) := by unfold caught; infer_instance

theorem locked (h : Side) :
    caught ((-3,-2),h) ∧ caught ((-2,-4),h) ∧ caught ((2,-2),h) := by
  cases h <;> decide

theorem rotates (a : caught p) (b : patch p.1) : caught (Lstep p) := by
  obtain ⟨q,r⟩ := a.2.resolve_left (fun h => h b)
  refine ⟨q,?_⟩
  rcases r with h | ⟨h,j⟩
  · exact .inl h
  · have e : Lstep (Lstep (Lstep (Lstep p))) = p := by
      obtain ⟨⟨x,y⟩,k⟩ := p
      cases k <;> simp [Lstep,Peel.forward,Parity.turn,Parity.turnLeft,neighbour] <;> omega
    exact .inr ⟨h,.inr ⟨j,e.symm ▸ a.1⟩⟩

theorem change (c : Compatible m w) (old : Template w F e i) (he : e.c < m)
    (last : Template w F d T) (lo : i ≤ t) (hi : t < T)
    (atp : AtPort w F t p) (z : zone p.1) :
    patch p.1 ∧ AtPort w F (t+1) (Lstep p) := by
  have a := growing w (F.place p.1) lo
  have b := growing w (F.place p.1) hi
  rw [FreeTurn.count,atp.1,ite_eq_left rfl] at b
  have h := between (d:=d) (e:=e) p.1 (FreeTurn.count w (F.place p.1) t) he
    (by have := old p.1 z;omega) (by have := last p.1 z;omega)
  obtain ⟨_,x,y⟩ := h.2
  rw [Nat.add_sub_cancel] at x y
  have r := c _ x
  rw [turn_rule] at r
  have rotor : w.turns[(orbit w t).read]?.getD .left = .left := by
    rw [State.read,symbol,atp.1,r]
    exact y
  exact ⟨h.1,by simp only [orbit,step,rotor,atp.1,atp.2,Lstep,Peel.forward,Frame.turn,Frame.move],
    by simp only [orbit,step,rotor,atp.2,Lstep,Peel.forward,Frame.turn]⟩

theorem cannot {t : Nat} {p : Pose} (c : Compatible m w) (old : Template w F e i) (he : e.c < m)
    (last : conditionAt d w T F) (lo : i ≤ t) (hi : t ≤ T)
    (atp : AtPort w F t p) (z : caught p) : False := by
  by_cases a : t=T
  · subst t
    have u := (F.inj _ _).mp (atp.1.symm.trans last.1)
    have eq := atp.2.symm.trans last.2.1
    have h : p.2 = .north := by
      generalize p.2 = v at *
      cases F with
      | mk _ f => cases f <;> cases v <;> first | rfl | contradiction
    exact z.1.2 (Prod.ext u h)
  obtain ⟨b,j⟩ := change c old he last.2.2 lo (by omega) atp z.1.1
  exact cannot c old he last (by omega : i ≤ t+1) (by omega) j (rotates z b)
termination_by T-t
decreasing_by omega

private theorem equalCount (c : Compatible m w) (old : Template w F e i) (he : e.c < m)
    (last : conditionAt d w T F) (lo : i ≤ t) (hi : t ≤ T)
    (x : Cell) (lock : ∀ h, caught (x,h)) :
    FreeTurn.count w (F.place x) t = FreeTurn.count w (F.place x) i := by
  induction lo with
  | refl => rfl
  | @step j a ih =>
    have neq : F.place x ≠ (orbit w j).cell := by
      intro hx
      have surj (h : Side) : ∃ k, F.dir k = h := by
        cases F with
        | mk _ dir => cases dir <;> cases h <;>
            first | exact ⟨.north,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.west,rfl⟩
      obtain ⟨k,h⟩ := surj (orbit w j).heading
      exact cannot c old he last a (by omega) ⟨hx.symm,h.symm⟩ (lock k)
    rw [FreeTurn.count,ite_eq_right neq,Nat.add_zero]
    exact ih (by omega)

theorem rigid (c : Compatible m w) (old : Template w F e i) (he : e.c < m)
    (last : conditionAt d w T F) (lo : i ≤ T) : e = d := by
  have eq (x : Cell) (z : ∀ h, caught (x,h)) : debit e x = debit d x := by
    have pos := (z .north).1.1
    have a := old x pos
    have b := last.2.2 x pos
    have := equalCount c old he last lo (Nat.le_refl _) x z
    omega
  have a := eq (-3,-2) (fun h => (locked h).1)
  have b := eq (-2,-4) (fun h => (locked h).2.1)
  have h := eq (2,-2) (fun h => (locked h).2.2)
  simp [debit,square] at a b h
  have ea := e.aa
  have eb := e.bb
  have ec := e.cc
  have da := d.aa
  have db := d.bb
  have dc := d.cc
  cases e; cases d
  simp only at *
  congr <;> omega

#print axioms rigid
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
