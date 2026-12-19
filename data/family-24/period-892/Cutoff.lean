import Frontier
import LeftRun
import ReadLLLL
import ReadLLLR
import ReadLLRL
import ReadLLRR
import ReadLRLL
import ReadLRLR
import ReadLRRL
import ReadLRRR
import ReadRLLL
import ReadRLLR
import ReadRLRL
import ReadRLRR
import ReadRRLL
import ReadRRLR
import ReadRRRL
import ReadRRRR

/-! A raw entrance puts an end to new ranks. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
open Lift Reachability FreeTurn Frontier Itinerary
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
variable {w v : Word} {m T t : Nat} {d : Second.Split m} {F : Frame}

theorem no_more (c : Compatible m w) (e : RawEntry w d T F) (i : Nat) :
    FreeTurn.count w (orbit w (T+i)).cell (T+i) < limit m := by
  let z := (run m (seed d) i).cell
  have a := Reachability.realised e.lift c
  have h := cap d z (i+1)
  rw [age,Multiplicity.countAt,ite_eq_left (show z = _ from rfl)] at h
  rw [a.cell,total a,e.visits _ (seed_front d i)]
  unfold limit
  unfold z at h
  omega

theorem cutoff {xs : List Rotor} {p : Cell} {h : Side}
    (c : Compatible m w) (e : RawEntry w d T F) (z : First xs w m t p h) :
    t < T ∧ limit m + xs.length < width w T := by
  have r := z.2.2.2.1
  rw [← z.2.1] at r
  have a : t < T := by
    by_cases ht : t < T
    · exact ht
    have y := no_more c e (t-T)
    rw [Nat.add_sub_of_le (by omega : T ≤ t),r] at y
    omega
  have v := (covers_iff (w:=w) (T:=T)).mpr (Nat.le_refl _) t a
  exact ⟨a,r ▸ v⟩

theorem frozen (c : Compatible m w) (e : RawEntry w d T F)
    (h : limit m ≤ width w T) :
    (∀ i, actual w i = actual v i) ↔ Agrees w v (width w T) := by
  refine ⟨fun u => exact_prefix.mp (fun i _ => u i),?_⟩
  intro a i
  have b : Covers w (i+1) (width w T) := by
    intro j _
    by_cases l : j < T
    · exact (covers_iff.mpr (Nat.le_refl _)) j l
    have x := no_more c e (j-T)
    rw [Nat.add_sub_of_le (by omega : T ≤ j)] at x
    exact Nat.lt_of_lt_of_le x h
  exact ((exact_prefix (w:=w) (v:=v) (T:=i+1)).mpr
    (fun k hk => a k (Nat.lt_of_lt_of_le hk (covers_iff.mp b)))) i (by omega)

theorem necessary (n : Nat) (hn : 9 ≤ n) {d : Second.Split (n-2)}
    (c : Compatible (n-2) w) (e : RawEntry w d T F) :
    292*n-224 < T ∧ 6*n+2 ≤ width w T := by
  cases a : letter w (limit (n-2)+0) <;>
    cases b : letter w (limit (n-2)+1) <;>
    cases g : letter w (limit (n-2)+2) <;>
    cases y : letter w (limit (n-2)+3)
  · obtain ⟨p,z⟩ := cutoff c e (nextLLLL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLLLR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLLRL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLLRR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLRLL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLRLR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLRRL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextLRRR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRLLL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRLLR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRLRL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRLRR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRRLL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRRLR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRRRL n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega
  · obtain ⟨p,z⟩ := cutoff c e (nextRRRR n (by omega) c (by
      intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact g
      · exact y))
    change limit (n-2)+4 < width w T at z
    unfold limit at z
    constructor <;> omega

#print axioms no_more
#print axioms cutoff
#print axioms frozen
#print axioms necessary
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
