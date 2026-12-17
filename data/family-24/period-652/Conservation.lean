import Match
import Inventory
import Mass

/-! Conservation across the boundary. A horizontal arrival has even
coordinate sum in the local frame, and a vertical one has odd sum.
Row and column weights are arbitrary. Interior trip order is unrestricted. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

variable {l l' : List Leg}

def vertical : Side → Bool
  | .north | .south => true
  | _ => false

def aligned (p : Pose) := (p.1.1+p.1.2)%2 = if vertical p.2 then 1 else 0
instance (p : Pose) : Decidable (aligned p) := by unfold aligned; infer_instance

def Good (l : List Leg) := ∀ z ∈ l, aligned z.inlet

theorem axis (p : Pose) (r : Rotor) (a : aligned p) : aligned (Peel.forward p r) := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  cases h <;> cases r <;>
    simp [aligned,vertical,Peel.forward,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour] at * <;> omega

def line (rows cols : Int → Nat) (p : Pose) :=
  if vertical p.2 then cols p.1.1 else rows p.1.2

def weight (rows cols : Int → Nat) (x : Cell) : Int :=
  if (x.1+x.2)%2=1 then (cols x.1 : Int)-rows x.2 else (rows x.2 : Int)-cols x.1

theorem swivel (a b : Int → Nat) (p : Pose) (r : Rotor) (h : aligned p) :
    weight a b p.1 = (line a b p : Int) - line a b (Peel.forward p r) := by
  obtain ⟨⟨x,y⟩,k⟩ := p
  cases k <;> cases r <;>
    simp [aligned,vertical,Peel.forward,Parity.turn,Parity.turnLeft,Parity.turnRight,
      neighbour,weight,line] at * <;> simp [h]

def total (w : Cell → Int) (f : Tape) : List Cell → Int
  | [] => 0
  | x::xs => (f x : Int)*w x + total w f xs

theorem increase (w : Cell → Int) (f : Tape) (x : Cell) (l : List Cell) (n : l.Nodup) :
    total w (put f x 1) l = total w f l + if x ∈ l then w x else 0 := by
  induction l with
  | nil => simp [total]
  | cons y l ih =>
    have z := List.nodup_cons.mp n
    simp only [total,ih z.2,List.mem_cons]
    by_cases q : x=y
    · subst y
      simp [put,z.1,Int.add_mul,Int.add_assoc,Int.add_comm]
    · simp [show put f x 1 y = f y by simp [put,Ne.symm q],q,Int.add_assoc]

def covered (f : Tape) := ∀ x, zone x → x ∉ Peel.panel → f x = 0

theorem bounded (d : Split m) (h : d.c < m) : covered (b111 d) := by
  intro x z n
  rw [target d h _ z]
  exact (outside_panel d x z n).2

theorem internal (a b : Int → Nat) (h : Run m p f q g k) (u : aligned p) (v : covered g) :
    covered f ∧ aligned q ∧
    total (weight a b) g panel - total (weight a b) f panel =
      (line a b p : Int) - line a b q := by
  induction h with
  | stop => exact ⟨v,u,by simp⟩
  | step p f l z e =>
    have pos : p.1 ∈ panel := by
      apply Classical.byContradiction
      intro hn
      have w := v p.1 z hn
      simp [put] at w
    refine ⟨?_,axis _ _ u,?_⟩
    · intro y hy no
      simpa [put,show y≠p.1 by intro eq;apply no; exact eq.symm ▸ pos] using v y hy no
    · rw [increase _ _ _ _ distinct_sites.1,ite_eq_left pos,swivel _ _ p l u]
      omega
  | seq _ last ih jh =>
    have monotone {p f q g k} (z : Run m p f q g k) (c : covered g) : covered f := by
      induction z with
      | stop => exact c
      | step p f l _ _ =>
        intro y h n
        have w := c y h n
        by_cases e : y=p.1 <;> simp [put,e] at w
        exact w
      | seq _ _ s t => exact s (t c)
    obtain ⟨f0,q0,t0⟩ := ih u (monotone last v)
    obtain ⟨_,r0,t1⟩ := jh q0 v
    exact ⟨f0,r0,by omega⟩

def net (a b : Int → Nat) (s : List Leg) : Int :=
  (bill (fun z => line a b z.inlet) s : Int) - bill (fun z => line a b z.outlet) s

theorem ledger (a b : Int → Nat) (h : Build m f l g) (u : Good l) (v : covered g) :
    covered f ∧ total (weight a b) g panel - total (weight a b) f panel = net a b l := by
  induction h with
  | nil => exact ⟨v,by simp [net,bill]⟩
  | once _ _ r =>
    obtain ⟨s,_,t⟩ := internal a b r (u _ (by exact .head _)) v
    exact ⟨s,by simpa [net,bill] using t⟩
  | join _ _ ih jh =>
    have h1 := jh (fun x hx => u _ (List.mem_append_right _ hx)) v
    have h2 := ih (fun x hx => u _ (List.mem_append_left _ hx)) h1.1
    refine ⟨h2.1,?_⟩
    have e := h1.2
    have f := h2.2
    simp only [net,combine,Int.natCast_add] at *
    omega

theorem plan_aligned (d : Split m) : Good (plan d) := by
  unfold Good
  simp only [plan,List.mem_append,or_assoc]
  intro z h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp [group1,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group2,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group3] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group4,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group5] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group6,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group7] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group8] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group9] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group10] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group11,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group12,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group13] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group14,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group15] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group16,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group17,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group18,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group19] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group20,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group21] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group22,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group23,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group24] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group25] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group26] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group27] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group28] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group29,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group30] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group31,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group32,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group33] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl
  · simp [group34,List.mem_replicate] at h
    first | subst z; rfl | obtain ⟨_,rfl⟩ := h; rfl | obtain ⟨rfl,_⟩ := h; rfl

theorem conservation (d : Split m) (hc : d.c < m)
    (h : Build m (fun _ => 0) l (b111 d)) (u : Good l) (a b : Int → Nat) :
    net a b l = (inventory m (fun p _ => line a b p) : Int) -
        inventory m (fun _ q => line a b q) := by
  rw [← (ledger a b h u (bounded d hc)).2,
      (ledger a b (load d hc) (plan_aligned d) (bounded d hc)).2]
  unfold net
  rw [flux d hc (fun p _ => line a b p),flux d hc (fun _ q => line a b q)]

def delta (n j : Int) := if j=n then 1 else 0

/-- Columns from −5 to 2, then rows from −5 to 1. Each
number counts arrivals minus departures across the boundary. -/
theorem balances (d : Split m) (hc : d.c < m)
    (h : Build m (fun _ => 0) l (b111 d)) (u : Good l) :
    net (fun _ => 0) (delta (-5)) l = (m : Int)+1 ∧
    net (fun _ => 0) (delta (-4)) l = 2*(m : Int)+2 ∧
    net (fun _ => 0) (delta (-3)) l = 3*(m : Int)+5 ∧
    net (fun _ => 0) (delta (-2)) l = 2*(m : Int)+2 ∧
    net (fun _ => 0) (delta (-1)) l = -((m : Int)+1) ∧
    net (fun _ => 0) (delta (0)) l = -((m : Int)+1) ∧
    net (fun _ => 0) (delta (1)) l = -((m : Int)+1) ∧
    net (fun _ => 0) (delta (2)) l = (m : Int)-1 ∧
    net (delta (-5)) (fun _ => 0) l = -(m : Int) ∧
    net (delta (-4)) (fun _ => 0) l = -(2*(m : Int)+3) ∧
    net (delta (-3)) (fun _ => 0) l = -(2*(m : Int)+1) ∧
    net (delta (-2)) (fun _ => 0) l = (m : Int)+2 ∧
    net (delta (-1)) (fun _ => 0) l = -((m : Int)+4) ∧
    net (delta (0)) (fun _ => 0) l = -(m : Int) ∧
    net (delta (1)) (fun _ => 0) l = 0 := by
  have ha := d.aa
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [conservation d hc h u]
    simp [inventory,line,vertical,delta] <;> omega

#print axioms balances
#print axioms ledger
#print axioms conservation
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
