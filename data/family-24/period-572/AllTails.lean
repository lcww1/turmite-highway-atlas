import Diversity
import Orders8

/-! Fix the length first. Each k-bit payload selects a distinct primitive
word, with one extra letter reserved to prevent a proper power. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace AllTails

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def Free (d : Second.Split 6) (k : Nat) :=
  ∃ (e : Second.Split 6) (T : Nat) (F : Frame), Same (turns d) (turns e) ∧ Diversity.Many e T F 132 k

theorem useBound {d e : Second.Split 6} {w : Word} {T B : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip) (b : Lift.Entry w T F e) (c : Lift.Compatible 6 w)
    (u : ∀ p, FreeTurn.count w p T ≤ B) (l : FreeTurn.limit 6 ≤ B)
    (r : B < w.turns.length) (j : B ≤ 132) (k : Nat) : Free d k := by
  have h := Balance.raw b u l r
  have z : Covers w T 132 := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  exact ⟨e,T,F,(same_iff d e).mpr a,Diversity.many h c (Nat.le_trans l j) z k⟩

theorem any_payload (d : Second.Split 6) (k : Nat) : Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=3-a := by omega
    have b1 : B=4-b := by omega
    have c1 : C=6-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=84) (T:=42930) (F:=Bound00.frame)
        (Or.inl rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=88) (T:=45989) (F:=Bound01.frame)
        (Or.inl rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=78) (T:=15107) (F:=Bound02.frame)
        (Or.inl rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=106) (T:=37406) (F:=Bound03.frame)
        (Or.inl rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=75) (T:=28859) (F:=Bound04.frame)
        (Or.inr rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=83) (T:=20635) (F:=Bound05.frame)
        (Or.inr rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=88) (T:=36631) (F:=Bound06.frame)
        (Or.inl rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=84) (T:=32556) (F:=Bound07.frame)
        (Or.inl rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=84) (T:=13545) (F:=Bound08.frame)
        (Or.inl rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=93) (T:=69400) (F:=Bound09.frame)
        (Or.inl rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=95) (T:=20721) (F:=Bound10.frame)
        (Or.inr rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=79) (T:=28581) (F:=Bound11.frame)
        (Or.inl rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=78) (T:=13325) (F:=Bound12.frame)
        (Or.inr rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=87) (T:=30520) (F:=Bound13.frame)
        (Or.inl rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=75) (T:=11595) (F:=Bound14.frame)
        (Or.inl rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=82) (T:=25811) (F:=Bound15.frame)
        (Or.inr rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=88) (T:=41114) (F:=Bound16.frame)
        (Or.inr rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=86) (T:=26934) (F:=Bound17.frame)
        (Or.inr rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=92) (T:=22353) (F:=Bound18.frame)
        (Or.inl rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=75) (T:=20437) (F:=Bound19.frame)
        (Or.inl rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=81) (T:=33555) (F:=Bound20.frame)
        (Or.inl rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=91) (T:=26563) (F:=Bound21.frame)
        (Or.inr rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=75) (T:=16929) (F:=Bound22.frame)
        (Or.inr rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=79) (T:=23445) (F:=Bound23.frame)
        (Or.inr rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=87) (T:=21803) (F:=Bound24.frame)
        (Or.inl rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=77) (T:=19131) (F:=Bound25.frame)
        (Or.inl rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=76) (T:=20729) (F:=Bound26.frame)
        (Or.inl rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=90) (T:=26393) (F:=Bound27.frame)
        (Or.inr rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=92) (T:=39236) (F:=Bound28.frame)
        (Or.inr rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=87) (T:=28249) (F:=Bound29.frame)
        (Or.inl rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=110) (T:=58403) (F:=Bound30.frame)
        (Or.inl rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=95) (T:=84873) (F:=Bound31.frame)
        (Or.inl rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=106) (T:=26473) (F:=Bound32.frame)
        (Or.inl rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=86) (T:=23205) (F:=Bound33.frame)
        (Or.inl rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=81) (T:=15773) (F:=Bound34.frame)
        (Or.inl rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=78) (T:=29806) (F:=Bound35.frame)
        (Or.inr rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound36.split) (w:=Bound36.rule) (B:=90) (T:=21807) (F:=Bound36.frame)
        (Or.inr rfl) Bound36.entered Bound36.prefix_agrees
        Bound36.bounded (by decide) (by rw [Bound36.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound37.split) (w:=Bound37.rule) (B:=87) (T:=33710) (F:=Bound37.frame)
        (Or.inr rfl) Bound37.entered Bound37.prefix_agrees
        Bound37.bounded (by decide) (by rw [Bound37.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound38.split) (w:=Bound38.rule) (B:=95) (T:=32183) (F:=Bound38.frame)
        (Or.inl rfl) Bound38.entered Bound38.prefix_agrees
        Bound38.bounded (by decide) (by rw [Bound38.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound39.split) (w:=Bound39.rule) (B:=102) (T:=13789) (F:=Bound39.frame)
        (Or.inl rfl) Bound39.entered Bound39.prefix_agrees
        Bound39.bounded (by decide) (by rw [Bound39.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound40.split) (w:=Bound40.rule) (B:=91) (T:=34747) (F:=Bound40.frame)
        (Or.inr rfl) Bound40.entered Bound40.prefix_agrees
        Bound40.bounded (by decide) (by rw [Bound40.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound41.split) (w:=Bound41.rule) (B:=85) (T:=19706) (F:=Bound41.frame)
        (Or.inl rfl) Bound41.entered Bound41.prefix_agrees
        Bound41.bounded (by decide) (by rw [Bound41.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound42.split) (w:=Bound42.rule) (B:=80) (T:=21098) (F:=Bound42.frame)
        (Or.inr rfl) Bound42.entered Bound42.prefix_agrees
        Bound42.bounded (by decide) (by rw [Bound42.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound43.split) (w:=Bound43.rule) (B:=102) (T:=34648) (F:=Bound43.frame)
        (Or.inr rfl) Bound43.entered Bound43.prefix_agrees
        Bound43.bounded (by decide) (by rw [Bound43.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound44.split) (w:=Bound44.rule) (B:=130) (T:=79235) (F:=Bound44.frame)
        (Or.inr rfl) Bound44.entered Bound44.prefix_agrees
        Bound44.bounded (by decide) (by rw [Bound44.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound45.split) (w:=Bound45.rule) (B:=110) (T:=19237) (F:=Bound45.frame)
        (Or.inl rfl) Bound45.entered Bound45.prefix_agrees
        Bound45.bounded (by decide) (by rw [Bound45.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound46.split) (w:=Bound46.rule) (B:=93) (T:=24108) (F:=Bound46.frame)
        (Or.inr rfl) Bound46.entered Bound46.prefix_agrees
        Bound46.bounded (by decide) (by rw [Bound46.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound47.split) (w:=Bound47.rule) (B:=81) (T:=30416) (F:=Bound47.frame)
        (Or.inl rfl) Bound47.entered Bound47.prefix_agrees
        Bound47.bounded (by decide) (by rw [Bound47.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound48.split) (w:=Bound48.rule) (B:=77) (T:=32336) (F:=Bound48.frame)
        (Or.inr rfl) Bound48.entered Bound48.prefix_agrees
        Bound48.bounded (by decide) (by rw [Bound48.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound49.split) (w:=Bound49.rule) (B:=76) (T:=34494) (F:=Bound49.frame)
        (Or.inr rfl) Bound49.entered Bound49.prefix_agrees
        Bound49.bounded (by decide) (by rw [Bound49.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound50.split) (w:=Bound50.rule) (B:=91) (T:=21084) (F:=Bound50.frame)
        (Or.inl rfl) Bound50.entered Bound50.prefix_agrees
        Bound50.bounded (by decide) (by rw [Bound50.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound51.split) (w:=Bound51.rule) (B:=82) (T:=19020) (F:=Bound51.frame)
        (Or.inr rfl) Bound51.entered Bound51.prefix_agrees
        Bound51.bounded (by decide) (by rw [Bound51.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound52.split) (w:=Bound52.rule) (B:=75) (T:=14404) (F:=Bound52.frame)
        (Or.inr rfl) Bound52.entered Bound52.prefix_agrees
        Bound52.bounded (by decide) (by rw [Bound52.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound53.split) (w:=Bound53.rule) (B:=91) (T:=47803) (F:=Bound53.frame)
        (Or.inr rfl) Bound53.entered Bound53.prefix_agrees
        Bound53.bounded (by decide) (by rw [Bound53.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound54.split) (w:=Bound54.rule) (B:=98) (T:=14920) (F:=Bound54.frame)
        (Or.inr rfl) Bound54.entered Bound54.prefix_agrees
        Bound54.bounded (by decide) (by rw [Bound54.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound55.split) (w:=Bound55.rule) (B:=77) (T:=23173) (F:=Bound55.frame)
        (Or.inr rfl) Bound55.entered Bound55.prefix_agrees
        Bound55.bounded (by decide) (by rw [Bound55.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound56.split) (w:=Bound56.rule) (B:=84) (T:=27845) (F:=Bound56.frame)
        (Or.inl rfl) Bound56.entered Bound56.prefix_agrees
        Bound56.bounded (by decide) (by rw [Bound56.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound57.split) (w:=Bound57.rule) (B:=89) (T:=29217) (F:=Bound57.frame)
        (Or.inl rfl) Bound57.entered Bound57.prefix_agrees
        Bound57.bounded (by decide) (by rw [Bound57.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound58.split) (w:=Bound58.rule) (B:=93) (T:=27183) (F:=Bound58.frame)
        (Or.inl rfl) Bound58.entered Bound58.prefix_agrees
        Bound58.bounded (by decide) (by rw [Bound58.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound59.split) (w:=Bound59.rule) (B:=132) (T:=95839) (F:=Bound59.frame)
        (Or.inl rfl) Bound59.entered Bound59.prefix_agrees
        Bound59.bounded (by decide) (by rw [Bound59.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound60.split) (w:=Bound60.rule) (B:=124) (T:=36491) (F:=Bound60.frame)
        (Or.inr rfl) Bound60.entered Bound60.prefix_agrees
        Bound60.bounded (by decide) (by rw [Bound60.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound61.split) (w:=Bound61.rule) (B:=83) (T:=23055) (F:=Bound61.frame)
        (Or.inr rfl) Bound61.entered Bound61.prefix_agrees
        Bound61.bounded (by decide) (by rw [Bound61.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound62.split) (w:=Bound62.rule) (B:=82) (T:=19274) (F:=Bound62.frame)
        (Or.inr rfl) Bound62.entered Bound62.prefix_agrees
        Bound62.bounded (by decide) (by rw [Bound62.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound63.split) (w:=Bound63.rule) (B:=83) (T:=24170) (F:=Bound63.frame)
        (Or.inr rfl) Bound63.entered Bound63.prefix_agrees
        Bound63.bounded (by decide) (by rw [Bound63.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound64.split) (w:=Bound64.rule) (B:=99) (T:=30409) (F:=Bound64.frame)
        (Or.inr rfl) Bound64.entered Bound64.prefix_agrees
        Bound64.bounded (by decide) (by rw [Bound64.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound65.split) (w:=Bound65.rule) (B:=96) (T:=40081) (F:=Bound65.frame)
        (Or.inr rfl) Bound65.entered Bound65.prefix_agrees
        Bound65.bounded (by decide) (by rw [Bound65.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound66.split) (w:=Bound66.rule) (B:=119) (T:=65758) (F:=Bound66.frame)
        (Or.inr rfl) Bound66.entered Bound66.prefix_agrees
        Bound66.bounded (by decide) (by rw [Bound66.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound67.split) (w:=Bound67.rule) (B:=81) (T:=27268) (F:=Bound67.frame)
        (Or.inl rfl) Bound67.entered Bound67.prefix_agrees
        Bound67.bounded (by decide) (by rw [Bound67.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound68.split) (w:=Bound68.rule) (B:=92) (T:=20548) (F:=Bound68.frame)
        (Or.inr rfl) Bound68.entered Bound68.prefix_agrees
        Bound68.bounded (by decide) (by rw [Bound68.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound69.split) (w:=Bound69.rule) (B:=88) (T:=18700) (F:=Bound69.frame)
        (Or.inl rfl) Bound69.entered Bound69.prefix_agrees
        Bound69.bounded (by decide) (by rw [Bound69.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound69.split) (w:=Bound69.rule) (B:=88) (T:=18700) (F:=Bound69.frame)
        (Or.inr rfl) Bound69.entered Bound69.prefix_agrees
        Bound69.bounded (by decide) (by rw [Bound69.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound68.split) (w:=Bound68.rule) (B:=92) (T:=20548) (F:=Bound68.frame)
        (Or.inl rfl) Bound68.entered Bound68.prefix_agrees
        Bound68.bounded (by decide) (by rw [Bound68.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound67.split) (w:=Bound67.rule) (B:=81) (T:=27268) (F:=Bound67.frame)
        (Or.inr rfl) Bound67.entered Bound67.prefix_agrees
        Bound67.bounded (by decide) (by rw [Bound67.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound66.split) (w:=Bound66.rule) (B:=119) (T:=65758) (F:=Bound66.frame)
        (Or.inl rfl) Bound66.entered Bound66.prefix_agrees
        Bound66.bounded (by decide) (by rw [Bound66.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound65.split) (w:=Bound65.rule) (B:=96) (T:=40081) (F:=Bound65.frame)
        (Or.inl rfl) Bound65.entered Bound65.prefix_agrees
        Bound65.bounded (by decide) (by rw [Bound65.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound64.split) (w:=Bound64.rule) (B:=99) (T:=30409) (F:=Bound64.frame)
        (Or.inl rfl) Bound64.entered Bound64.prefix_agrees
        Bound64.bounded (by decide) (by rw [Bound64.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound63.split) (w:=Bound63.rule) (B:=83) (T:=24170) (F:=Bound63.frame)
        (Or.inl rfl) Bound63.entered Bound63.prefix_agrees
        Bound63.bounded (by decide) (by rw [Bound63.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound62.split) (w:=Bound62.rule) (B:=82) (T:=19274) (F:=Bound62.frame)
        (Or.inl rfl) Bound62.entered Bound62.prefix_agrees
        Bound62.bounded (by decide) (by rw [Bound62.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound61.split) (w:=Bound61.rule) (B:=83) (T:=23055) (F:=Bound61.frame)
        (Or.inl rfl) Bound61.entered Bound61.prefix_agrees
        Bound61.bounded (by decide) (by rw [Bound61.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound60.split) (w:=Bound60.rule) (B:=124) (T:=36491) (F:=Bound60.frame)
        (Or.inl rfl) Bound60.entered Bound60.prefix_agrees
        Bound60.bounded (by decide) (by rw [Bound60.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound59.split) (w:=Bound59.rule) (B:=132) (T:=95839) (F:=Bound59.frame)
        (Or.inr rfl) Bound59.entered Bound59.prefix_agrees
        Bound59.bounded (by decide) (by rw [Bound59.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound58.split) (w:=Bound58.rule) (B:=93) (T:=27183) (F:=Bound58.frame)
        (Or.inr rfl) Bound58.entered Bound58.prefix_agrees
        Bound58.bounded (by decide) (by rw [Bound58.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound57.split) (w:=Bound57.rule) (B:=89) (T:=29217) (F:=Bound57.frame)
        (Or.inr rfl) Bound57.entered Bound57.prefix_agrees
        Bound57.bounded (by decide) (by rw [Bound57.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound56.split) (w:=Bound56.rule) (B:=84) (T:=27845) (F:=Bound56.frame)
        (Or.inr rfl) Bound56.entered Bound56.prefix_agrees
        Bound56.bounded (by decide) (by rw [Bound56.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound55.split) (w:=Bound55.rule) (B:=77) (T:=23173) (F:=Bound55.frame)
        (Or.inl rfl) Bound55.entered Bound55.prefix_agrees
        Bound55.bounded (by decide) (by rw [Bound55.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound54.split) (w:=Bound54.rule) (B:=98) (T:=14920) (F:=Bound54.frame)
        (Or.inl rfl) Bound54.entered Bound54.prefix_agrees
        Bound54.bounded (by decide) (by rw [Bound54.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound53.split) (w:=Bound53.rule) (B:=91) (T:=47803) (F:=Bound53.frame)
        (Or.inl rfl) Bound53.entered Bound53.prefix_agrees
        Bound53.bounded (by decide) (by rw [Bound53.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound52.split) (w:=Bound52.rule) (B:=75) (T:=14404) (F:=Bound52.frame)
        (Or.inl rfl) Bound52.entered Bound52.prefix_agrees
        Bound52.bounded (by decide) (by rw [Bound52.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound51.split) (w:=Bound51.rule) (B:=82) (T:=19020) (F:=Bound51.frame)
        (Or.inl rfl) Bound51.entered Bound51.prefix_agrees
        Bound51.bounded (by decide) (by rw [Bound51.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound50.split) (w:=Bound50.rule) (B:=91) (T:=21084) (F:=Bound50.frame)
        (Or.inr rfl) Bound50.entered Bound50.prefix_agrees
        Bound50.bounded (by decide) (by rw [Bound50.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound49.split) (w:=Bound49.rule) (B:=76) (T:=34494) (F:=Bound49.frame)
        (Or.inl rfl) Bound49.entered Bound49.prefix_agrees
        Bound49.bounded (by decide) (by rw [Bound49.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound48.split) (w:=Bound48.rule) (B:=77) (T:=32336) (F:=Bound48.frame)
        (Or.inl rfl) Bound48.entered Bound48.prefix_agrees
        Bound48.bounded (by decide) (by rw [Bound48.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound47.split) (w:=Bound47.rule) (B:=81) (T:=30416) (F:=Bound47.frame)
        (Or.inr rfl) Bound47.entered Bound47.prefix_agrees
        Bound47.bounded (by decide) (by rw [Bound47.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound46.split) (w:=Bound46.rule) (B:=93) (T:=24108) (F:=Bound46.frame)
        (Or.inl rfl) Bound46.entered Bound46.prefix_agrees
        Bound46.bounded (by decide) (by rw [Bound46.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound45.split) (w:=Bound45.rule) (B:=110) (T:=19237) (F:=Bound45.frame)
        (Or.inr rfl) Bound45.entered Bound45.prefix_agrees
        Bound45.bounded (by decide) (by rw [Bound45.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound44.split) (w:=Bound44.rule) (B:=130) (T:=79235) (F:=Bound44.frame)
        (Or.inl rfl) Bound44.entered Bound44.prefix_agrees
        Bound44.bounded (by decide) (by rw [Bound44.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound43.split) (w:=Bound43.rule) (B:=102) (T:=34648) (F:=Bound43.frame)
        (Or.inl rfl) Bound43.entered Bound43.prefix_agrees
        Bound43.bounded (by decide) (by rw [Bound43.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound42.split) (w:=Bound42.rule) (B:=80) (T:=21098) (F:=Bound42.frame)
        (Or.inl rfl) Bound42.entered Bound42.prefix_agrees
        Bound42.bounded (by decide) (by rw [Bound42.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound41.split) (w:=Bound41.rule) (B:=85) (T:=19706) (F:=Bound41.frame)
        (Or.inr rfl) Bound41.entered Bound41.prefix_agrees
        Bound41.bounded (by decide) (by rw [Bound41.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound40.split) (w:=Bound40.rule) (B:=91) (T:=34747) (F:=Bound40.frame)
        (Or.inl rfl) Bound40.entered Bound40.prefix_agrees
        Bound40.bounded (by decide) (by rw [Bound40.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound39.split) (w:=Bound39.rule) (B:=102) (T:=13789) (F:=Bound39.frame)
        (Or.inr rfl) Bound39.entered Bound39.prefix_agrees
        Bound39.bounded (by decide) (by rw [Bound39.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound38.split) (w:=Bound38.rule) (B:=95) (T:=32183) (F:=Bound38.frame)
        (Or.inr rfl) Bound38.entered Bound38.prefix_agrees
        Bound38.bounded (by decide) (by rw [Bound38.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound37.split) (w:=Bound37.rule) (B:=87) (T:=33710) (F:=Bound37.frame)
        (Or.inl rfl) Bound37.entered Bound37.prefix_agrees
        Bound37.bounded (by decide) (by rw [Bound37.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound36.split) (w:=Bound36.rule) (B:=90) (T:=21807) (F:=Bound36.frame)
        (Or.inl rfl) Bound36.entered Bound36.prefix_agrees
        Bound36.bounded (by decide) (by rw [Bound36.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=78) (T:=29806) (F:=Bound35.frame)
        (Or.inl rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=81) (T:=15773) (F:=Bound34.frame)
        (Or.inr rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=86) (T:=23205) (F:=Bound33.frame)
        (Or.inr rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=106) (T:=26473) (F:=Bound32.frame)
        (Or.inr rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=95) (T:=84873) (F:=Bound31.frame)
        (Or.inr rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=110) (T:=58403) (F:=Bound30.frame)
        (Or.inr rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=87) (T:=28249) (F:=Bound29.frame)
        (Or.inr rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=92) (T:=39236) (F:=Bound28.frame)
        (Or.inl rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=90) (T:=26393) (F:=Bound27.frame)
        (Or.inl rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=76) (T:=20729) (F:=Bound26.frame)
        (Or.inr rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=77) (T:=19131) (F:=Bound25.frame)
        (Or.inr rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=87) (T:=21803) (F:=Bound24.frame)
        (Or.inr rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=79) (T:=23445) (F:=Bound23.frame)
        (Or.inl rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=75) (T:=16929) (F:=Bound22.frame)
        (Or.inl rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=91) (T:=26563) (F:=Bound21.frame)
        (Or.inl rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=81) (T:=33555) (F:=Bound20.frame)
        (Or.inr rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=75) (T:=20437) (F:=Bound19.frame)
        (Or.inr rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=92) (T:=22353) (F:=Bound18.frame)
        (Or.inr rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=86) (T:=26934) (F:=Bound17.frame)
        (Or.inl rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=88) (T:=41114) (F:=Bound16.frame)
        (Or.inl rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=82) (T:=25811) (F:=Bound15.frame)
        (Or.inl rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=75) (T:=11595) (F:=Bound14.frame)
        (Or.inr rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=87) (T:=30520) (F:=Bound13.frame)
        (Or.inr rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=78) (T:=13325) (F:=Bound12.frame)
        (Or.inl rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=79) (T:=28581) (F:=Bound11.frame)
        (Or.inr rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=95) (T:=20721) (F:=Bound10.frame)
        (Or.inl rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=93) (T:=69400) (F:=Bound09.frame)
        (Or.inr rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=84) (T:=13545) (F:=Bound08.frame)
        (Or.inr rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=84) (T:=32556) (F:=Bound07.frame)
        (Or.inr rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=88) (T:=36631) (F:=Bound06.frame)
        (Or.inr rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=83) (T:=20635) (F:=Bound05.frame)
        (Or.inl rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=75) (T:=28859) (F:=Bound04.frame)
        (Or.inl rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=106) (T:=37406) (F:=Bound03.frame)
        (Or.inr rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=78) (T:=15107) (F:=Bound02.frame)
        (Or.inr rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=88) (T:=45989) (F:=Bound01.frame)
        (Or.inr rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=84) (T:=42930) (F:=Bound00.frame)
        (Or.inr rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k

#print axioms any_payload
end AllTails
