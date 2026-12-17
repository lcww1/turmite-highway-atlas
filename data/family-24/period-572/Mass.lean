import Stencil

/-! Count prior departures, including all changes of square counts. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Lift Reachability
variable {m : Nat}
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

def panel : List Cell := [
  (-5, 0),(-5, 1),(-4, -3),(-4, -2),(-4, -1),
  (-4, 0),(-4, 1),(-3, -4),(-3, -3),(-3, -2),
  (-3, -1),(-3, 0),(-2, -5),(-2, -4),(-2, -3),
  (-2, -2),(-2, -1),(-2, 0),(-1, -5),(-1, -4),
  (-1, -3),(-1, -2),(-1, -1),(-1, 0),(-1, 1),
  (0, -4),(0, -3),(0, -2),(0, -1),(0, 0),
  (0, 1),(1, -3),(1, -2),(1, -1),(2, -3),
  (2, -2),(2, -1),(3, -3),(3, -2)]

theorem distinct_sites : panel.Nodup ∧ ∀ p ∈ panel, zone p := by decide +kernel

theorem outside_panel (d : Split m) (p : Cell) (hp : zone p) (hn : p ∉ panel) :
    prior d p = 0 ∧ s14 d p = 0 := by
  have t := stencil d p hp
  simp only [panel,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have l : full m p = 0 ∧ reduced m p = 0 := by
    rcases hn with ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38⟩
    simp only [full,reduced,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,↓reduceIte,ite_self,and_self]
  obtain ⟨a,b⟩ := t
  omega

def mass (ps : List Cell) (g : Tape) := (ps.map g).sum

theorem add_mass (ps : List Cell) (g f v : Tape)
    (a : ∀ p ∈ ps, g p + f p = v p) : mass ps g + mass ps f = mass ps v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have b := a p (by simp)
    have c := ih (fun x hx => a x (by simp [hx]))
    unfold mass at *
    simp only [List.map_cons,List.sum_cons]
    omega

theorem deductions (d : Split m) :
    mass panel (debit d) = 4*(d.a+d.b+d.c) := by
  simp [mass,panel,debit,square]
  omega

private theorem arithmetic {a b c d e k : Nat} (x : a + b = c) (y : b = d) (z : c + k = e) :
    a + d + k = e := by omega

private theorem entrance_sum (m : Nat) (h : 3 ≤ m) :
    mass panel (full m) + 101 = 86*(m+2) := by
  have base : mass panel (full m) = (2*(m+2)-4) + ((1*(m+2)-3) + ((4*(m+2)-6) + ((3*(m+2)-4) + ((2*(m+2)-1) + ((2*(m+2)-4) + ((1*(m+2)-3) + ((5*(m+2)-1) + ((4*(m+2)-2) + ((3*(m+2)-4) + ((2*(m+2)-4) + ((1*(m+2)-2) + ((4*(m+2)-5) + ((4*(m+2)-3) + ((4*(m+2)-2) + ((3*(m+2)-1) + ((2*(m+2)-1) + ((1*(m+2)-2) + ((3*(m+2)-3) + ((3*(m+2)-3) + ((3*(m+2)-4) + ((3*(m+2)-4) + ((2*(m+2)-2) + ((2*(m+2)-3) + ((1*(m+2)-2) + ((2*(m+2)-0) + ((2*(m+2)-1) + ((2*(m+2)-4) + ((1*(m+2)-2) + ((1*(m+2)-2) + ((1*(m+2)-2) + ((2*(m+2)-1) + ((2*(m+2)-2) + ((1*(m+2)-2) + ((2*(m+2)-3) + ((2*(m+2)-3) + ((1*(m+2)-2) + ((1*(m+2)-2) + ((1*(m+2)-2) + (0))))))))))))))))))))))))))))))))))))))) := by rfl
  refine Eq.trans (congrArg (· + 101) base) ?_
  rw [show 2*(m+2)-4 = 2*(m-3)+6 by omega]
  rw [show 1*(m+2)-3 = 1*(m-3)+2 by omega]
  rw [show 4*(m+2)-6 = 4*(m-3)+14 by omega]
  rw [show 3*(m+2)-4 = 3*(m-3)+11 by omega]
  rw [show 2*(m+2)-1 = 2*(m-3)+9 by omega]
  rw [show 5*(m+2)-1 = 5*(m-3)+24 by omega]
  rw [show 4*(m+2)-2 = 4*(m-3)+18 by omega]
  rw [show 1*(m+2)-2 = 1*(m-3)+3 by omega]
  rw [show 4*(m+2)-5 = 4*(m-3)+15 by omega]
  rw [show 4*(m+2)-3 = 4*(m-3)+17 by omega]
  rw [show 3*(m+2)-1 = 3*(m-3)+14 by omega]
  rw [show 3*(m+2)-3 = 3*(m-3)+12 by omega]
  rw [show 2*(m+2)-2 = 2*(m-3)+8 by omega]
  rw [show 2*(m+2)-3 = 2*(m-3)+7 by omega]
  omega

theorem entrance_mass (d : Split m) :
    mass panel (prior d) + 4*(d.a+d.b+d.c) + 101 = 86*(m+2) := by
  have h := d.aa
  have eq := add_mass panel (prior d) (debit d) (full m)
    (fun p hp => (stencil d p (distinct_sites.2 p hp)).1)
  exact arithmetic eq (deductions d) (entrance_sum m (by omega))


private theorem approach_sum (m : Nat) (h : 3 ≤ m) :
    mass panel (reduced m) + 80 = 74*(m+2) := by
  have base : mass panel (reduced m) = (2*(m+2)-4) + ((1*(m+2)-3) + ((4*(m+2)-6) + ((3*(m+2)-4) + ((2*(m+2)-1) + ((2*(m+2)-4) + ((1*(m+2)-3) + ((5*(m+2)-1) + ((4*(m+2)-2) + ((3*(m+2)-4) + ((2*(m+2)-4) + ((1*(m+2)-2) + ((4*(m+2)-5) + ((4*(m+2)-3) + ((3*(m+2)+1) + ((2*(m+2)+1) + ((2*(m+2)-2) + ((1*(m+2)-2) + ((3*(m+2)-3) + ((3*(m+2)-3) + ((2*(m+2)-1) + ((1*(m+2)+1) + ((1*(m+2)-1) + ((1*(m+2)-2) + (0 + ((2*(m+2)-0) + ((2*(m+2)-1) + ((1*(m+2)-2) + (0 + (0 + (0 + ((2*(m+2)-2) + ((2*(m+2)-3) + ((1*(m+2)-2) + ((2*(m+2)-4) + ((2*(m+2)-3) + ((1*(m+2)-2) + ((1*(m+2)-2) + ((1*(m+2)-2) + (0))))))))))))))))))))))))))))))))))))))) := by rfl
  refine Eq.trans (congrArg (· + 80) base) ?_
  rw [show 2*(m+2)-4 = 2*(m-3)+6 by omega]
  rw [show 1*(m+2)-3 = 1*(m-3)+2 by omega]
  rw [show 4*(m+2)-6 = 4*(m-3)+14 by omega]
  rw [show 3*(m+2)-4 = 3*(m-3)+11 by omega]
  rw [show 2*(m+2)-1 = 2*(m-3)+9 by omega]
  rw [show 5*(m+2)-1 = 5*(m-3)+24 by omega]
  rw [show 4*(m+2)-2 = 4*(m-3)+18 by omega]
  rw [show 1*(m+2)-2 = 1*(m-3)+3 by omega]
  rw [show 4*(m+2)-5 = 4*(m-3)+15 by omega]
  rw [show 4*(m+2)-3 = 4*(m-3)+17 by omega]
  rw [show 2*(m+2)-2 = 2*(m-3)+8 by omega]
  rw [show 3*(m+2)-3 = 3*(m-3)+12 by omega]
  rw [show 1*(m+2)-1 = 1*(m-3)+4 by omega]
  rw [show 2*(m+2)-3 = 2*(m-3)+7 by omega]
  omega

theorem approach_mass (d : Split m) :
    mass panel (s14 d) + 4*(d.a+d.b+d.c) + 80 = 74*(m+2) := by
  have h := d.aa
  have eq := add_mass panel (s14 d) (debit d) (reduced m)
    (fun p hp => (stencil d p (distinct_sites.2 p hp)).2)
  exact arithmetic eq (deductions d) (approach_sum m (by omega))


#print axioms outside_panel
#print axioms entrance_mass
#print axioms approach_mass
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
