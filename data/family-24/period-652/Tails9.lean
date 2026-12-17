import Diversity
import Direct9

/-! Fix the length first. Each k-bit payload selects a distinct primitive
word, with one extra letter reserved to prevent a proper power. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Tails9

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def Free (d : Second.Split 7) (k : Nat) :=
  ∃ (e : Second.Split 7) (T : Nat) (F : Frame), Same (turns d) (turns e) ∧ Diversity.Many e T F 165 k

theorem useBound {d e : Second.Split 7} {w : Word} {T B : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip) (b : Lift.Entry w T F e) (c : Lift.Compatible 7 w)
    (u : ∀ p, FreeTurn.count w p T ≤ B) (l : FreeTurn.limit 7 ≤ B)
    (r : B < w.turns.length) (j : B ≤ 165) (k : Nat) : Free d k := by
  have h := Balance.raw b u l r
  have z : Covers w T 165 := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  exact ⟨e,T,F,(same_iff d e).mpr a,Diversity.many h c (Nat.le_trans l j) z k⟩

theorem any_payload (d : Second.Split 7) (k : Nat) : Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=4-a := by omega
    have b1 : B=5-b := by omega
    have c1 : C=7-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=83) (T:=11139) (F:=Bound00.frame)
        (Or.inr rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=105) (T:=14428) (F:=Bound01.frame)
        (Or.inr rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=109) (T:=11849) (F:=Bound02.frame)
        (Or.inr rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=146) (T:=65709) (F:=Bound03.frame)
        (Or.inl rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=106) (T:=56265) (F:=Bound04.frame)
        (Or.inr rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=103) (T:=20111) (F:=Bound05.frame)
        (Or.inl rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=112) (T:=44114) (F:=Bound06.frame)
        (Or.inl rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=82) (T:=14935) (F:=Bound07.frame)
        (Or.inl rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=82) (T:=13163) (F:=Bound08.frame)
        (Or.inr rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=140) (T:=45882) (F:=Bound09.frame)
        (Or.inr rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=120) (T:=21380) (F:=Bound10.frame)
        (Or.inr rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=99) (T:=24577) (F:=Bound11.frame)
        (Or.inr rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=118) (T:=23927) (F:=Bound12.frame)
        (Or.inl rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=130) (T:=43225) (F:=Bound13.frame)
        (Or.inl rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=127) (T:=33715) (F:=Bound14.frame)
        (Or.inl rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=87) (T:=12582) (F:=Bound15.frame)
        (Or.inr rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=102) (T:=36148) (F:=Bound16.frame)
        (Or.inr rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=101) (T:=11896) (F:=Bound17.frame)
        (Or.inr rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=95) (T:=19707) (F:=Bound18.frame)
        (Or.inl rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=110) (T:=55395) (F:=Bound19.frame)
        (Or.inr rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=165) (T:=89993) (F:=Bound20.frame)
        (Or.inr rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=107) (T:=20969) (F:=Bound21.frame)
        (Or.inl rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=115) (T:=58124) (F:=Bound22.frame)
        (Or.inl rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=126) (T:=33105) (F:=Bound23.frame)
        (Or.inl rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=98) (T:=13239) (F:=Bound24.frame)
        (Or.inr rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=107) (T:=12878) (F:=Bound25.frame)
        (Or.inl rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=94) (T:=18865) (F:=Bound26.frame)
        (Or.inl rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=116) (T:=33337) (F:=Bound27.frame)
        (Or.inl rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=97) (T:=35042) (F:=Bound28.frame)
        (Or.inl rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=124) (T:=32391) (F:=Bound29.frame)
        (Or.inl rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=129) (T:=48064) (F:=Bound30.frame)
        (Or.inr rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=89) (T:=22983) (F:=Bound31.frame)
        (Or.inr rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=131) (T:=42040) (F:=Bound32.frame)
        (Or.inr rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=94) (T:=34927) (F:=Bound33.frame)
        (Or.inr rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=124) (T:=60885) (F:=Bound34.frame)
        (Or.inr rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=108) (T:=43079) (F:=Bound35.frame)
        (Or.inl rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound36.split) (w:=Bound36.rule) (B:=129) (T:=25675) (F:=Bound36.frame)
        (Or.inl rfl) Bound36.entered Bound36.prefix_agrees
        Bound36.bounded (by decide) (by rw [Bound36.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound37.split) (w:=Bound37.rule) (B:=118) (T:=47817) (F:=Bound37.frame)
        (Or.inl rfl) Bound37.entered Bound37.prefix_agrees
        Bound37.bounded (by decide) (by rw [Bound37.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound38.split) (w:=Bound38.rule) (B:=128) (T:=41601) (F:=Bound38.frame)
        (Or.inr rfl) Bound38.entered Bound38.prefix_agrees
        Bound38.bounded (by decide) (by rw [Bound38.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound39.split) (w:=Bound39.rule) (B:=97) (T:=13655) (F:=Bound39.frame)
        (Or.inl rfl) Bound39.entered Bound39.prefix_agrees
        Bound39.bounded (by decide) (by rw [Bound39.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound40.split) (w:=Bound40.rule) (B:=112) (T:=15527) (F:=Bound40.frame)
        (Or.inl rfl) Bound40.entered Bound40.prefix_agrees
        Bound40.bounded (by decide) (by rw [Bound40.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound41.split) (w:=Bound41.rule) (B:=96) (T:=15328) (F:=Bound41.frame)
        (Or.inr rfl) Bound41.entered Bound41.prefix_agrees
        Bound41.bounded (by decide) (by rw [Bound41.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound42.split) (w:=Bound42.rule) (B:=133) (T:=36515) (F:=Bound42.frame)
        (Or.inl rfl) Bound42.entered Bound42.prefix_agrees
        Bound42.bounded (by decide) (by rw [Bound42.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound43.split) (w:=Bound43.rule) (B:=145) (T:=32951) (F:=Bound43.frame)
        (Or.inr rfl) Bound43.entered Bound43.prefix_agrees
        Bound43.bounded (by decide) (by rw [Bound43.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound44.split) (w:=Bound44.rule) (B:=133) (T:=33065) (F:=Bound44.frame)
        (Or.inr rfl) Bound44.entered Bound44.prefix_agrees
        Bound44.bounded (by decide) (by rw [Bound44.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound45.split) (w:=Bound45.rule) (B:=103) (T:=28751) (F:=Bound45.frame)
        (Or.inl rfl) Bound45.entered Bound45.prefix_agrees
        Bound45.bounded (by decide) (by rw [Bound45.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound46.split) (w:=Bound46.rule) (B:=96) (T:=21060) (F:=Bound46.frame)
        (Or.inr rfl) Bound46.entered Bound46.prefix_agrees
        Bound46.bounded (by decide) (by rw [Bound46.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound47.split) (w:=Bound47.rule) (B:=91) (T:=16131) (F:=Bound47.frame)
        (Or.inl rfl) Bound47.entered Bound47.prefix_agrees
        Bound47.bounded (by decide) (by rw [Bound47.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound48.split) (w:=Bound48.rule) (B:=144) (T:=50900) (F:=Bound48.frame)
        (Or.inr rfl) Bound48.entered Bound48.prefix_agrees
        Bound48.bounded (by decide) (by rw [Bound48.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound49.split) (w:=Bound49.rule) (B:=114) (T:=52192) (F:=Bound49.frame)
        (Or.inr rfl) Bound49.entered Bound49.prefix_agrees
        Bound49.bounded (by decide) (by rw [Bound49.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound50.split) (w:=Bound50.rule) (B:=96) (T:=30518) (F:=Bound50.frame)
        (Or.inr rfl) Bound50.entered Bound50.prefix_agrees
        Bound50.bounded (by decide) (by rw [Bound50.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound51.split) (w:=Bound51.rule) (B:=94) (T:=29157) (F:=Bound51.frame)
        (Or.inr rfl) Bound51.entered Bound51.prefix_agrees
        Bound51.bounded (by decide) (by rw [Bound51.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound52.split) (w:=Bound52.rule) (B:=94) (T:=16445) (F:=Bound52.frame)
        (Or.inr rfl) Bound52.entered Bound52.prefix_agrees
        Bound52.bounded (by decide) (by rw [Bound52.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound53.split) (w:=Bound53.rule) (B:=94) (T:=28230) (F:=Bound53.frame)
        (Or.inr rfl) Bound53.entered Bound53.prefix_agrees
        Bound53.bounded (by decide) (by rw [Bound53.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound54.split) (w:=Bound54.rule) (B:=102) (T:=30176) (F:=Bound54.frame)
        (Or.inr rfl) Bound54.entered Bound54.prefix_agrees
        Bound54.bounded (by decide) (by rw [Bound54.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound55.split) (w:=Bound55.rule) (B:=134) (T:=54443) (F:=Bound55.frame)
        (Or.inr rfl) Bound55.entered Bound55.prefix_agrees
        Bound55.bounded (by decide) (by rw [Bound55.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound56.split) (w:=Bound56.rule) (B:=85) (T:=10923) (F:=Bound56.frame)
        (Or.inr rfl) Bound56.entered Bound56.prefix_agrees
        Bound56.bounded (by decide) (by rw [Bound56.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound57.split) (w:=Bound57.rule) (B:=127) (T:=32079) (F:=Bound57.frame)
        (Or.inl rfl) Bound57.entered Bound57.prefix_agrees
        Bound57.bounded (by decide) (by rw [Bound57.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound58.split) (w:=Bound58.rule) (B:=128) (T:=36974) (F:=Bound58.frame)
        (Or.inr rfl) Bound58.entered Bound58.prefix_agrees
        Bound58.bounded (by decide) (by rw [Bound58.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound59.split) (w:=Bound59.rule) (B:=132) (T:=43983) (F:=Bound59.frame)
        (Or.inr rfl) Bound59.entered Bound59.prefix_agrees
        Bound59.bounded (by decide) (by rw [Bound59.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound60.split) (w:=Bound60.rule) (B:=131) (T:=45207) (F:=Bound60.frame)
        (Or.inr rfl) Bound60.entered Bound60.prefix_agrees
        Bound60.bounded (by decide) (by rw [Bound60.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound61.split) (w:=Bound61.rule) (B:=97) (T:=28975) (F:=Bound61.frame)
        (Or.inr rfl) Bound61.entered Bound61.prefix_agrees
        Bound61.bounded (by decide) (by rw [Bound61.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound62.split) (w:=Bound62.rule) (B:=113) (T:=22114) (F:=Bound62.frame)
        (Or.inr rfl) Bound62.entered Bound62.prefix_agrees
        Bound62.bounded (by decide) (by rw [Bound62.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound63.split) (w:=Bound63.rule) (B:=109) (T:=16646) (F:=Bound63.frame)
        (Or.inr rfl) Bound63.entered Bound63.prefix_agrees
        Bound63.bounded (by decide) (by rw [Bound63.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound64.split) (w:=Bound64.rule) (B:=95) (T:=29142) (F:=Bound64.frame)
        (Or.inr rfl) Bound64.entered Bound64.prefix_agrees
        Bound64.bounded (by decide) (by rw [Bound64.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound65.split) (w:=Bound65.rule) (B:=96) (T:=21032) (F:=Bound65.frame)
        (Or.inr rfl) Bound65.entered Bound65.prefix_agrees
        Bound65.bounded (by decide) (by rw [Bound65.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound66.split) (w:=Bound66.rule) (B:=107) (T:=18443) (F:=Bound66.frame)
        (Or.inl rfl) Bound66.entered Bound66.prefix_agrees
        Bound66.bounded (by decide) (by rw [Bound66.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound67.split) (w:=Bound67.rule) (B:=146) (T:=52155) (F:=Bound67.frame)
        (Or.inr rfl) Bound67.entered Bound67.prefix_agrees
        Bound67.bounded (by decide) (by rw [Bound67.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound68.split) (w:=Bound68.rule) (B:=95) (T:=16125) (F:=Bound68.frame)
        (Or.inr rfl) Bound68.entered Bound68.prefix_agrees
        Bound68.bounded (by decide) (by rw [Bound68.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound69.split) (w:=Bound69.rule) (B:=85) (T:=33843) (F:=Bound69.frame)
        (Or.inr rfl) Bound69.entered Bound69.prefix_agrees
        Bound69.bounded (by decide) (by rw [Bound69.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound70.split) (w:=Bound70.rule) (B:=134) (T:=25914) (F:=Bound70.frame)
        (Or.inr rfl) Bound70.entered Bound70.prefix_agrees
        Bound70.bounded (by decide) (by rw [Bound70.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound71.split) (w:=Bound71.rule) (B:=105) (T:=40150) (F:=Bound71.frame)
        (Or.inr rfl) Bound71.entered Bound71.prefix_agrees
        Bound71.bounded (by decide) (by rw [Bound71.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound72.split) (w:=Bound72.rule) (B:=123) (T:=22359) (F:=Bound72.frame)
        (Or.inr rfl) Bound72.entered Bound72.prefix_agrees
        Bound72.bounded (by decide) (by rw [Bound72.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound73.split) (w:=Bound73.rule) (B:=110) (T:=33153) (F:=Bound73.frame)
        (Or.inr rfl) Bound73.entered Bound73.prefix_agrees
        Bound73.bounded (by decide) (by rw [Bound73.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound74.split) (w:=Bound74.rule) (B:=132) (T:=37723) (F:=Bound74.frame)
        (Or.inl rfl) Bound74.entered Bound74.prefix_agrees
        Bound74.bounded (by decide) (by rw [Bound74.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound75.split) (w:=Bound75.rule) (B:=106) (T:=18921) (F:=Bound75.frame)
        (Or.inl rfl) Bound75.entered Bound75.prefix_agrees
        Bound75.bounded (by decide) (by rw [Bound75.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound76.split) (w:=Bound76.rule) (B:=116) (T:=29353) (F:=Bound76.frame)
        (Or.inr rfl) Bound76.entered Bound76.prefix_agrees
        Bound76.bounded (by decide) (by rw [Bound76.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound77.split) (w:=Bound77.rule) (B:=139) (T:=37945) (F:=Bound77.frame)
        (Or.inr rfl) Bound77.entered Bound77.prefix_agrees
        Bound77.bounded (by decide) (by rw [Bound77.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound78.split) (w:=Bound78.rule) (B:=129) (T:=54771) (F:=Bound78.frame)
        (Or.inl rfl) Bound78.entered Bound78.prefix_agrees
        Bound78.bounded (by decide) (by rw [Bound78.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound79.split) (w:=Bound79.rule) (B:=97) (T:=35963) (F:=Bound79.frame)
        (Or.inl rfl) Bound79.entered Bound79.prefix_agrees
        Bound79.bounded (by decide) (by rw [Bound79.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound80.split) (w:=Bound80.rule) (B:=110) (T:=16308) (F:=Bound80.frame)
        (Or.inr rfl) Bound80.entered Bound80.prefix_agrees
        Bound80.bounded (by decide) (by rw [Bound80.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound81.split) (w:=Bound81.rule) (B:=97) (T:=20070) (F:=Bound81.frame)
        (Or.inl rfl) Bound81.entered Bound81.prefix_agrees
        Bound81.bounded (by decide) (by rw [Bound81.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound82.split) (w:=Bound82.rule) (B:=112) (T:=17509) (F:=Bound82.frame)
        (Or.inr rfl) Bound82.entered Bound82.prefix_agrees
        Bound82.bounded (by decide) (by rw [Bound82.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound83.split) (w:=Bound83.rule) (B:=88) (T:=18873) (F:=Bound83.frame)
        (Or.inl rfl) Bound83.entered Bound83.prefix_agrees
        Bound83.bounded (by decide) (by rw [Bound83.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound84.split) (w:=Bound84.rule) (B:=120) (T:=20589) (F:=Bound84.frame)
        (Or.inr rfl) Bound84.entered Bound84.prefix_agrees
        Bound84.bounded (by decide) (by rw [Bound84.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound85.split) (w:=Bound85.rule) (B:=109) (T:=28543) (F:=Bound85.frame)
        (Or.inr rfl) Bound85.entered Bound85.prefix_agrees
        Bound85.bounded (by decide) (by rw [Bound85.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound86.split) (w:=Bound86.rule) (B:=123) (T:=47458) (F:=Bound86.frame)
        (Or.inl rfl) Bound86.entered Bound86.prefix_agrees
        Bound86.bounded (by decide) (by rw [Bound86.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound87.split) (w:=Bound87.rule) (B:=110) (T:=29096) (F:=Bound87.frame)
        (Or.inr rfl) Bound87.entered Bound87.prefix_agrees
        Bound87.bounded (by decide) (by rw [Bound87.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound88.split) (w:=Bound88.rule) (B:=120) (T:=34742) (F:=Bound88.frame)
        (Or.inl rfl) Bound88.entered Bound88.prefix_agrees
        Bound88.bounded (by decide) (by rw [Bound88.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound89.split) (w:=Bound89.rule) (B:=106) (T:=35199) (F:=Bound89.frame)
        (Or.inr rfl) Bound89.entered Bound89.prefix_agrees
        Bound89.bounded (by decide) (by rw [Bound89.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound90.split) (w:=Bound90.rule) (B:=90) (T:=17847) (F:=Bound90.frame)
        (Or.inl rfl) Bound90.entered Bound90.prefix_agrees
        Bound90.bounded (by decide) (by rw [Bound90.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound91.split) (w:=Bound91.rule) (B:=115) (T:=33765) (F:=Bound91.frame)
        (Or.inr rfl) Bound91.entered Bound91.prefix_agrees
        Bound91.bounded (by decide) (by rw [Bound91.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound92.split) (w:=Bound92.rule) (B:=129) (T:=35906) (F:=Bound92.frame)
        (Or.inr rfl) Bound92.entered Bound92.prefix_agrees
        Bound92.bounded (by decide) (by rw [Bound92.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound93.split) (w:=Bound93.rule) (B:=86) (T:=14979) (F:=Bound93.frame)
        (Or.inr rfl) Bound93.entered Bound93.prefix_agrees
        Bound93.bounded (by decide) (by rw [Bound93.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound94.split) (w:=Bound94.rule) (B:=113) (T:=13262) (F:=Bound94.frame)
        (Or.inr rfl) Bound94.entered Bound94.prefix_agrees
        Bound94.bounded (by decide) (by rw [Bound94.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound95.split) (w:=Bound95.rule) (B:=107) (T:=25973) (F:=Bound95.frame)
        (Or.inr rfl) Bound95.entered Bound95.prefix_agrees
        Bound95.bounded (by decide) (by rw [Bound95.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound96.split) (w:=Bound96.rule) (B:=96) (T:=15944) (F:=Bound96.frame)
        (Or.inr rfl) Bound96.entered Bound96.prefix_agrees
        Bound96.bounded (by decide) (by rw [Bound96.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound97.split) (w:=Bound97.rule) (B:=87) (T:=12128) (F:=Bound97.frame)
        (Or.inr rfl) Bound97.entered Bound97.prefix_agrees
        Bound97.bounded (by decide) (by rw [Bound97.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound98.split) (w:=Bound98.rule) (B:=128) (T:=21077) (F:=Bound98.frame)
        (Or.inr rfl) Bound98.entered Bound98.prefix_agrees
        Bound98.bounded (by decide) (by rw [Bound98.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound99.split) (w:=Bound99.rule) (B:=122) (T:=43149) (F:=Bound99.frame)
        (Or.inr rfl) Bound99.entered Bound99.prefix_agrees
        Bound99.bounded (by decide) (by rw [Bound99.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound100.split) (w:=Bound100.rule) (B:=108) (T:=30295) (F:=Bound100.frame)
        (Or.inr rfl) Bound100.entered Bound100.prefix_agrees
        Bound100.bounded (by decide) (by rw [Bound100.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound101.split) (w:=Bound101.rule) (B:=88) (T:=20760) (F:=Bound101.frame)
        (Or.inr rfl) Bound101.entered Bound101.prefix_agrees
        Bound101.bounded (by decide) (by rw [Bound101.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound102.split) (w:=Bound102.rule) (B:=105) (T:=15964) (F:=Bound102.frame)
        (Or.inl rfl) Bound102.entered Bound102.prefix_agrees
        Bound102.bounded (by decide) (by rw [Bound102.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound103.split) (w:=Bound103.rule) (B:=104) (T:=19230) (F:=Bound103.frame)
        (Or.inl rfl) Bound103.entered Bound103.prefix_agrees
        Bound103.bounded (by decide) (by rw [Bound103.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound104.split) (w:=Bound104.rule) (B:=88) (T:=12403) (F:=Bound104.frame)
        (Or.inr rfl) Bound104.entered Bound104.prefix_agrees
        Bound104.bounded (by decide) (by rw [Bound104.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound105.split) (w:=Bound105.rule) (B:=112) (T:=18456) (F:=Bound105.frame)
        (Or.inr rfl) Bound105.entered Bound105.prefix_agrees
        Bound105.bounded (by decide) (by rw [Bound105.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound106.split) (w:=Bound106.rule) (B:=133) (T:=67198) (F:=Bound106.frame)
        (Or.inl rfl) Bound106.entered Bound106.prefix_agrees
        Bound106.bounded (by decide) (by rw [Bound106.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound107.split) (w:=Bound107.rule) (B:=131) (T:=35054) (F:=Bound107.frame)
        (Or.inr rfl) Bound107.entered Bound107.prefix_agrees
        Bound107.bounded (by decide) (by rw [Bound107.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound108.split) (w:=Bound108.rule) (B:=108) (T:=22225) (F:=Bound108.frame)
        (Or.inl rfl) Bound108.entered Bound108.prefix_agrees
        Bound108.bounded (by decide) (by rw [Bound108.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound109.split) (w:=Bound109.rule) (B:=146) (T:=34651) (F:=Bound109.frame)
        (Or.inr rfl) Bound109.entered Bound109.prefix_agrees
        Bound109.bounded (by decide) (by rw [Bound109.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound110.split) (w:=Bound110.rule) (B:=108) (T:=19540) (F:=Bound110.frame)
        (Or.inl rfl) Bound110.entered Bound110.prefix_agrees
        Bound110.bounded (by decide) (by rw [Bound110.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound111.split) (w:=Bound111.rule) (B:=96) (T:=23611) (F:=Bound111.frame)
        (Or.inl rfl) Bound111.entered Bound111.prefix_agrees
        Bound111.bounded (by decide) (by rw [Bound111.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound112.split) (w:=Bound112.rule) (B:=80) (T:=13425) (F:=Bound112.frame)
        (Or.inr rfl) Bound112.entered Bound112.prefix_agrees
        Bound112.bounded (by decide) (by rw [Bound112.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound113.split) (w:=Bound113.rule) (B:=92) (T:=10576) (F:=Bound113.frame)
        (Or.inr rfl) Bound113.entered Bound113.prefix_agrees
        Bound113.bounded (by decide) (by rw [Bound113.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound114.split) (w:=Bound114.rule) (B:=131) (T:=46409) (F:=Bound114.frame)
        (Or.inl rfl) Bound114.entered Bound114.prefix_agrees
        Bound114.bounded (by decide) (by rw [Bound114.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound115.split) (w:=Bound115.rule) (B:=128) (T:=30241) (F:=Bound115.frame)
        (Or.inr rfl) Bound115.entered Bound115.prefix_agrees
        Bound115.bounded (by decide) (by rw [Bound115.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound116.split) (w:=Bound116.rule) (B:=160) (T:=37905) (F:=Bound116.frame)
        (Or.inr rfl) Bound116.entered Bound116.prefix_agrees
        Bound116.bounded (by decide) (by rw [Bound116.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound117.split) (w:=Bound117.rule) (B:=132) (T:=34827) (F:=Bound117.frame)
        (Or.inr rfl) Bound117.entered Bound117.prefix_agrees
        Bound117.bounded (by decide) (by rw [Bound117.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound118.split) (w:=Bound118.rule) (B:=101) (T:=22234) (F:=Bound118.frame)
        (Or.inr rfl) Bound118.entered Bound118.prefix_agrees
        Bound118.bounded (by decide) (by rw [Bound118.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound119.split) (w:=Bound119.rule) (B:=98) (T:=15241) (F:=Bound119.frame)
        (Or.inl rfl) Bound119.entered Bound119.prefix_agrees
        Bound119.bounded (by decide) (by rw [Bound119.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound119.split) (w:=Bound119.rule) (B:=98) (T:=15241) (F:=Bound119.frame)
        (Or.inr rfl) Bound119.entered Bound119.prefix_agrees
        Bound119.bounded (by decide) (by rw [Bound119.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound118.split) (w:=Bound118.rule) (B:=101) (T:=22234) (F:=Bound118.frame)
        (Or.inl rfl) Bound118.entered Bound118.prefix_agrees
        Bound118.bounded (by decide) (by rw [Bound118.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound117.split) (w:=Bound117.rule) (B:=132) (T:=34827) (F:=Bound117.frame)
        (Or.inl rfl) Bound117.entered Bound117.prefix_agrees
        Bound117.bounded (by decide) (by rw [Bound117.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound116.split) (w:=Bound116.rule) (B:=160) (T:=37905) (F:=Bound116.frame)
        (Or.inl rfl) Bound116.entered Bound116.prefix_agrees
        Bound116.bounded (by decide) (by rw [Bound116.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound115.split) (w:=Bound115.rule) (B:=128) (T:=30241) (F:=Bound115.frame)
        (Or.inl rfl) Bound115.entered Bound115.prefix_agrees
        Bound115.bounded (by decide) (by rw [Bound115.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound114.split) (w:=Bound114.rule) (B:=131) (T:=46409) (F:=Bound114.frame)
        (Or.inr rfl) Bound114.entered Bound114.prefix_agrees
        Bound114.bounded (by decide) (by rw [Bound114.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound113.split) (w:=Bound113.rule) (B:=92) (T:=10576) (F:=Bound113.frame)
        (Or.inl rfl) Bound113.entered Bound113.prefix_agrees
        Bound113.bounded (by decide) (by rw [Bound113.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound112.split) (w:=Bound112.rule) (B:=80) (T:=13425) (F:=Bound112.frame)
        (Or.inl rfl) Bound112.entered Bound112.prefix_agrees
        Bound112.bounded (by decide) (by rw [Bound112.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound111.split) (w:=Bound111.rule) (B:=96) (T:=23611) (F:=Bound111.frame)
        (Or.inr rfl) Bound111.entered Bound111.prefix_agrees
        Bound111.bounded (by decide) (by rw [Bound111.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound110.split) (w:=Bound110.rule) (B:=108) (T:=19540) (F:=Bound110.frame)
        (Or.inr rfl) Bound110.entered Bound110.prefix_agrees
        Bound110.bounded (by decide) (by rw [Bound110.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound109.split) (w:=Bound109.rule) (B:=146) (T:=34651) (F:=Bound109.frame)
        (Or.inl rfl) Bound109.entered Bound109.prefix_agrees
        Bound109.bounded (by decide) (by rw [Bound109.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound108.split) (w:=Bound108.rule) (B:=108) (T:=22225) (F:=Bound108.frame)
        (Or.inr rfl) Bound108.entered Bound108.prefix_agrees
        Bound108.bounded (by decide) (by rw [Bound108.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound107.split) (w:=Bound107.rule) (B:=131) (T:=35054) (F:=Bound107.frame)
        (Or.inl rfl) Bound107.entered Bound107.prefix_agrees
        Bound107.bounded (by decide) (by rw [Bound107.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound106.split) (w:=Bound106.rule) (B:=133) (T:=67198) (F:=Bound106.frame)
        (Or.inr rfl) Bound106.entered Bound106.prefix_agrees
        Bound106.bounded (by decide) (by rw [Bound106.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound105.split) (w:=Bound105.rule) (B:=112) (T:=18456) (F:=Bound105.frame)
        (Or.inl rfl) Bound105.entered Bound105.prefix_agrees
        Bound105.bounded (by decide) (by rw [Bound105.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound104.split) (w:=Bound104.rule) (B:=88) (T:=12403) (F:=Bound104.frame)
        (Or.inl rfl) Bound104.entered Bound104.prefix_agrees
        Bound104.bounded (by decide) (by rw [Bound104.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound103.split) (w:=Bound103.rule) (B:=104) (T:=19230) (F:=Bound103.frame)
        (Or.inr rfl) Bound103.entered Bound103.prefix_agrees
        Bound103.bounded (by decide) (by rw [Bound103.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound102.split) (w:=Bound102.rule) (B:=105) (T:=15964) (F:=Bound102.frame)
        (Or.inr rfl) Bound102.entered Bound102.prefix_agrees
        Bound102.bounded (by decide) (by rw [Bound102.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound101.split) (w:=Bound101.rule) (B:=88) (T:=20760) (F:=Bound101.frame)
        (Or.inl rfl) Bound101.entered Bound101.prefix_agrees
        Bound101.bounded (by decide) (by rw [Bound101.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound100.split) (w:=Bound100.rule) (B:=108) (T:=30295) (F:=Bound100.frame)
        (Or.inl rfl) Bound100.entered Bound100.prefix_agrees
        Bound100.bounded (by decide) (by rw [Bound100.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound99.split) (w:=Bound99.rule) (B:=122) (T:=43149) (F:=Bound99.frame)
        (Or.inl rfl) Bound99.entered Bound99.prefix_agrees
        Bound99.bounded (by decide) (by rw [Bound99.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound98.split) (w:=Bound98.rule) (B:=128) (T:=21077) (F:=Bound98.frame)
        (Or.inl rfl) Bound98.entered Bound98.prefix_agrees
        Bound98.bounded (by decide) (by rw [Bound98.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound97.split) (w:=Bound97.rule) (B:=87) (T:=12128) (F:=Bound97.frame)
        (Or.inl rfl) Bound97.entered Bound97.prefix_agrees
        Bound97.bounded (by decide) (by rw [Bound97.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound96.split) (w:=Bound96.rule) (B:=96) (T:=15944) (F:=Bound96.frame)
        (Or.inl rfl) Bound96.entered Bound96.prefix_agrees
        Bound96.bounded (by decide) (by rw [Bound96.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound95.split) (w:=Bound95.rule) (B:=107) (T:=25973) (F:=Bound95.frame)
        (Or.inl rfl) Bound95.entered Bound95.prefix_agrees
        Bound95.bounded (by decide) (by rw [Bound95.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound94.split) (w:=Bound94.rule) (B:=113) (T:=13262) (F:=Bound94.frame)
        (Or.inl rfl) Bound94.entered Bound94.prefix_agrees
        Bound94.bounded (by decide) (by rw [Bound94.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound93.split) (w:=Bound93.rule) (B:=86) (T:=14979) (F:=Bound93.frame)
        (Or.inl rfl) Bound93.entered Bound93.prefix_agrees
        Bound93.bounded (by decide) (by rw [Bound93.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound92.split) (w:=Bound92.rule) (B:=129) (T:=35906) (F:=Bound92.frame)
        (Or.inl rfl) Bound92.entered Bound92.prefix_agrees
        Bound92.bounded (by decide) (by rw [Bound92.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound91.split) (w:=Bound91.rule) (B:=115) (T:=33765) (F:=Bound91.frame)
        (Or.inl rfl) Bound91.entered Bound91.prefix_agrees
        Bound91.bounded (by decide) (by rw [Bound91.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound90.split) (w:=Bound90.rule) (B:=90) (T:=17847) (F:=Bound90.frame)
        (Or.inr rfl) Bound90.entered Bound90.prefix_agrees
        Bound90.bounded (by decide) (by rw [Bound90.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound89.split) (w:=Bound89.rule) (B:=106) (T:=35199) (F:=Bound89.frame)
        (Or.inl rfl) Bound89.entered Bound89.prefix_agrees
        Bound89.bounded (by decide) (by rw [Bound89.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound88.split) (w:=Bound88.rule) (B:=120) (T:=34742) (F:=Bound88.frame)
        (Or.inr rfl) Bound88.entered Bound88.prefix_agrees
        Bound88.bounded (by decide) (by rw [Bound88.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound87.split) (w:=Bound87.rule) (B:=110) (T:=29096) (F:=Bound87.frame)
        (Or.inl rfl) Bound87.entered Bound87.prefix_agrees
        Bound87.bounded (by decide) (by rw [Bound87.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound86.split) (w:=Bound86.rule) (B:=123) (T:=47458) (F:=Bound86.frame)
        (Or.inr rfl) Bound86.entered Bound86.prefix_agrees
        Bound86.bounded (by decide) (by rw [Bound86.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound85.split) (w:=Bound85.rule) (B:=109) (T:=28543) (F:=Bound85.frame)
        (Or.inl rfl) Bound85.entered Bound85.prefix_agrees
        Bound85.bounded (by decide) (by rw [Bound85.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound84.split) (w:=Bound84.rule) (B:=120) (T:=20589) (F:=Bound84.frame)
        (Or.inl rfl) Bound84.entered Bound84.prefix_agrees
        Bound84.bounded (by decide) (by rw [Bound84.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound83.split) (w:=Bound83.rule) (B:=88) (T:=18873) (F:=Bound83.frame)
        (Or.inr rfl) Bound83.entered Bound83.prefix_agrees
        Bound83.bounded (by decide) (by rw [Bound83.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound82.split) (w:=Bound82.rule) (B:=112) (T:=17509) (F:=Bound82.frame)
        (Or.inl rfl) Bound82.entered Bound82.prefix_agrees
        Bound82.bounded (by decide) (by rw [Bound82.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound81.split) (w:=Bound81.rule) (B:=97) (T:=20070) (F:=Bound81.frame)
        (Or.inr rfl) Bound81.entered Bound81.prefix_agrees
        Bound81.bounded (by decide) (by rw [Bound81.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound80.split) (w:=Bound80.rule) (B:=110) (T:=16308) (F:=Bound80.frame)
        (Or.inl rfl) Bound80.entered Bound80.prefix_agrees
        Bound80.bounded (by decide) (by rw [Bound80.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound79.split) (w:=Bound79.rule) (B:=97) (T:=35963) (F:=Bound79.frame)
        (Or.inr rfl) Bound79.entered Bound79.prefix_agrees
        Bound79.bounded (by decide) (by rw [Bound79.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound78.split) (w:=Bound78.rule) (B:=129) (T:=54771) (F:=Bound78.frame)
        (Or.inr rfl) Bound78.entered Bound78.prefix_agrees
        Bound78.bounded (by decide) (by rw [Bound78.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound77.split) (w:=Bound77.rule) (B:=139) (T:=37945) (F:=Bound77.frame)
        (Or.inl rfl) Bound77.entered Bound77.prefix_agrees
        Bound77.bounded (by decide) (by rw [Bound77.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound76.split) (w:=Bound76.rule) (B:=116) (T:=29353) (F:=Bound76.frame)
        (Or.inl rfl) Bound76.entered Bound76.prefix_agrees
        Bound76.bounded (by decide) (by rw [Bound76.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound75.split) (w:=Bound75.rule) (B:=106) (T:=18921) (F:=Bound75.frame)
        (Or.inr rfl) Bound75.entered Bound75.prefix_agrees
        Bound75.bounded (by decide) (by rw [Bound75.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound74.split) (w:=Bound74.rule) (B:=132) (T:=37723) (F:=Bound74.frame)
        (Or.inr rfl) Bound74.entered Bound74.prefix_agrees
        Bound74.bounded (by decide) (by rw [Bound74.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound73.split) (w:=Bound73.rule) (B:=110) (T:=33153) (F:=Bound73.frame)
        (Or.inl rfl) Bound73.entered Bound73.prefix_agrees
        Bound73.bounded (by decide) (by rw [Bound73.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound72.split) (w:=Bound72.rule) (B:=123) (T:=22359) (F:=Bound72.frame)
        (Or.inl rfl) Bound72.entered Bound72.prefix_agrees
        Bound72.bounded (by decide) (by rw [Bound72.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound71.split) (w:=Bound71.rule) (B:=105) (T:=40150) (F:=Bound71.frame)
        (Or.inl rfl) Bound71.entered Bound71.prefix_agrees
        Bound71.bounded (by decide) (by rw [Bound71.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound70.split) (w:=Bound70.rule) (B:=134) (T:=25914) (F:=Bound70.frame)
        (Or.inl rfl) Bound70.entered Bound70.prefix_agrees
        Bound70.bounded (by decide) (by rw [Bound70.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound69.split) (w:=Bound69.rule) (B:=85) (T:=33843) (F:=Bound69.frame)
        (Or.inl rfl) Bound69.entered Bound69.prefix_agrees
        Bound69.bounded (by decide) (by rw [Bound69.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound68.split) (w:=Bound68.rule) (B:=95) (T:=16125) (F:=Bound68.frame)
        (Or.inl rfl) Bound68.entered Bound68.prefix_agrees
        Bound68.bounded (by decide) (by rw [Bound68.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound67.split) (w:=Bound67.rule) (B:=146) (T:=52155) (F:=Bound67.frame)
        (Or.inl rfl) Bound67.entered Bound67.prefix_agrees
        Bound67.bounded (by decide) (by rw [Bound67.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound66.split) (w:=Bound66.rule) (B:=107) (T:=18443) (F:=Bound66.frame)
        (Or.inr rfl) Bound66.entered Bound66.prefix_agrees
        Bound66.bounded (by decide) (by rw [Bound66.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound65.split) (w:=Bound65.rule) (B:=96) (T:=21032) (F:=Bound65.frame)
        (Or.inl rfl) Bound65.entered Bound65.prefix_agrees
        Bound65.bounded (by decide) (by rw [Bound65.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound64.split) (w:=Bound64.rule) (B:=95) (T:=29142) (F:=Bound64.frame)
        (Or.inl rfl) Bound64.entered Bound64.prefix_agrees
        Bound64.bounded (by decide) (by rw [Bound64.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound63.split) (w:=Bound63.rule) (B:=109) (T:=16646) (F:=Bound63.frame)
        (Or.inl rfl) Bound63.entered Bound63.prefix_agrees
        Bound63.bounded (by decide) (by rw [Bound63.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound62.split) (w:=Bound62.rule) (B:=113) (T:=22114) (F:=Bound62.frame)
        (Or.inl rfl) Bound62.entered Bound62.prefix_agrees
        Bound62.bounded (by decide) (by rw [Bound62.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound61.split) (w:=Bound61.rule) (B:=97) (T:=28975) (F:=Bound61.frame)
        (Or.inl rfl) Bound61.entered Bound61.prefix_agrees
        Bound61.bounded (by decide) (by rw [Bound61.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound60.split) (w:=Bound60.rule) (B:=131) (T:=45207) (F:=Bound60.frame)
        (Or.inl rfl) Bound60.entered Bound60.prefix_agrees
        Bound60.bounded (by decide) (by rw [Bound60.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound59.split) (w:=Bound59.rule) (B:=132) (T:=43983) (F:=Bound59.frame)
        (Or.inl rfl) Bound59.entered Bound59.prefix_agrees
        Bound59.bounded (by decide) (by rw [Bound59.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound58.split) (w:=Bound58.rule) (B:=128) (T:=36974) (F:=Bound58.frame)
        (Or.inl rfl) Bound58.entered Bound58.prefix_agrees
        Bound58.bounded (by decide) (by rw [Bound58.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound57.split) (w:=Bound57.rule) (B:=127) (T:=32079) (F:=Bound57.frame)
        (Or.inr rfl) Bound57.entered Bound57.prefix_agrees
        Bound57.bounded (by decide) (by rw [Bound57.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound56.split) (w:=Bound56.rule) (B:=85) (T:=10923) (F:=Bound56.frame)
        (Or.inl rfl) Bound56.entered Bound56.prefix_agrees
        Bound56.bounded (by decide) (by rw [Bound56.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound55.split) (w:=Bound55.rule) (B:=134) (T:=54443) (F:=Bound55.frame)
        (Or.inl rfl) Bound55.entered Bound55.prefix_agrees
        Bound55.bounded (by decide) (by rw [Bound55.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound54.split) (w:=Bound54.rule) (B:=102) (T:=30176) (F:=Bound54.frame)
        (Or.inl rfl) Bound54.entered Bound54.prefix_agrees
        Bound54.bounded (by decide) (by rw [Bound54.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound53.split) (w:=Bound53.rule) (B:=94) (T:=28230) (F:=Bound53.frame)
        (Or.inl rfl) Bound53.entered Bound53.prefix_agrees
        Bound53.bounded (by decide) (by rw [Bound53.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound52.split) (w:=Bound52.rule) (B:=94) (T:=16445) (F:=Bound52.frame)
        (Or.inl rfl) Bound52.entered Bound52.prefix_agrees
        Bound52.bounded (by decide) (by rw [Bound52.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound51.split) (w:=Bound51.rule) (B:=94) (T:=29157) (F:=Bound51.frame)
        (Or.inl rfl) Bound51.entered Bound51.prefix_agrees
        Bound51.bounded (by decide) (by rw [Bound51.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound50.split) (w:=Bound50.rule) (B:=96) (T:=30518) (F:=Bound50.frame)
        (Or.inl rfl) Bound50.entered Bound50.prefix_agrees
        Bound50.bounded (by decide) (by rw [Bound50.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound49.split) (w:=Bound49.rule) (B:=114) (T:=52192) (F:=Bound49.frame)
        (Or.inl rfl) Bound49.entered Bound49.prefix_agrees
        Bound49.bounded (by decide) (by rw [Bound49.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound48.split) (w:=Bound48.rule) (B:=144) (T:=50900) (F:=Bound48.frame)
        (Or.inl rfl) Bound48.entered Bound48.prefix_agrees
        Bound48.bounded (by decide) (by rw [Bound48.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound47.split) (w:=Bound47.rule) (B:=91) (T:=16131) (F:=Bound47.frame)
        (Or.inr rfl) Bound47.entered Bound47.prefix_agrees
        Bound47.bounded (by decide) (by rw [Bound47.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound46.split) (w:=Bound46.rule) (B:=96) (T:=21060) (F:=Bound46.frame)
        (Or.inl rfl) Bound46.entered Bound46.prefix_agrees
        Bound46.bounded (by decide) (by rw [Bound46.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound45.split) (w:=Bound45.rule) (B:=103) (T:=28751) (F:=Bound45.frame)
        (Or.inr rfl) Bound45.entered Bound45.prefix_agrees
        Bound45.bounded (by decide) (by rw [Bound45.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound44.split) (w:=Bound44.rule) (B:=133) (T:=33065) (F:=Bound44.frame)
        (Or.inl rfl) Bound44.entered Bound44.prefix_agrees
        Bound44.bounded (by decide) (by rw [Bound44.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound43.split) (w:=Bound43.rule) (B:=145) (T:=32951) (F:=Bound43.frame)
        (Or.inl rfl) Bound43.entered Bound43.prefix_agrees
        Bound43.bounded (by decide) (by rw [Bound43.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound42.split) (w:=Bound42.rule) (B:=133) (T:=36515) (F:=Bound42.frame)
        (Or.inr rfl) Bound42.entered Bound42.prefix_agrees
        Bound42.bounded (by decide) (by rw [Bound42.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound41.split) (w:=Bound41.rule) (B:=96) (T:=15328) (F:=Bound41.frame)
        (Or.inl rfl) Bound41.entered Bound41.prefix_agrees
        Bound41.bounded (by decide) (by rw [Bound41.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound40.split) (w:=Bound40.rule) (B:=112) (T:=15527) (F:=Bound40.frame)
        (Or.inr rfl) Bound40.entered Bound40.prefix_agrees
        Bound40.bounded (by decide) (by rw [Bound40.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound39.split) (w:=Bound39.rule) (B:=97) (T:=13655) (F:=Bound39.frame)
        (Or.inr rfl) Bound39.entered Bound39.prefix_agrees
        Bound39.bounded (by decide) (by rw [Bound39.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound38.split) (w:=Bound38.rule) (B:=128) (T:=41601) (F:=Bound38.frame)
        (Or.inl rfl) Bound38.entered Bound38.prefix_agrees
        Bound38.bounded (by decide) (by rw [Bound38.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound37.split) (w:=Bound37.rule) (B:=118) (T:=47817) (F:=Bound37.frame)
        (Or.inr rfl) Bound37.entered Bound37.prefix_agrees
        Bound37.bounded (by decide) (by rw [Bound37.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound36.split) (w:=Bound36.rule) (B:=129) (T:=25675) (F:=Bound36.frame)
        (Or.inr rfl) Bound36.entered Bound36.prefix_agrees
        Bound36.bounded (by decide) (by rw [Bound36.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=108) (T:=43079) (F:=Bound35.frame)
        (Or.inr rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=124) (T:=60885) (F:=Bound34.frame)
        (Or.inl rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=94) (T:=34927) (F:=Bound33.frame)
        (Or.inl rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=131) (T:=42040) (F:=Bound32.frame)
        (Or.inl rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=89) (T:=22983) (F:=Bound31.frame)
        (Or.inl rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=129) (T:=48064) (F:=Bound30.frame)
        (Or.inl rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=124) (T:=32391) (F:=Bound29.frame)
        (Or.inr rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=97) (T:=35042) (F:=Bound28.frame)
        (Or.inr rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=116) (T:=33337) (F:=Bound27.frame)
        (Or.inr rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=94) (T:=18865) (F:=Bound26.frame)
        (Or.inr rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=107) (T:=12878) (F:=Bound25.frame)
        (Or.inr rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=98) (T:=13239) (F:=Bound24.frame)
        (Or.inl rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=126) (T:=33105) (F:=Bound23.frame)
        (Or.inr rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=115) (T:=58124) (F:=Bound22.frame)
        (Or.inr rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=107) (T:=20969) (F:=Bound21.frame)
        (Or.inr rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=165) (T:=89993) (F:=Bound20.frame)
        (Or.inl rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=110) (T:=55395) (F:=Bound19.frame)
        (Or.inl rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=95) (T:=19707) (F:=Bound18.frame)
        (Or.inr rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=101) (T:=11896) (F:=Bound17.frame)
        (Or.inl rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=102) (T:=36148) (F:=Bound16.frame)
        (Or.inl rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=87) (T:=12582) (F:=Bound15.frame)
        (Or.inl rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=127) (T:=33715) (F:=Bound14.frame)
        (Or.inr rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=130) (T:=43225) (F:=Bound13.frame)
        (Or.inr rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=118) (T:=23927) (F:=Bound12.frame)
        (Or.inr rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=99) (T:=24577) (F:=Bound11.frame)
        (Or.inl rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=120) (T:=21380) (F:=Bound10.frame)
        (Or.inl rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=140) (T:=45882) (F:=Bound09.frame)
        (Or.inl rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=82) (T:=13163) (F:=Bound08.frame)
        (Or.inl rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=82) (T:=14935) (F:=Bound07.frame)
        (Or.inr rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=112) (T:=44114) (F:=Bound06.frame)
        (Or.inr rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=103) (T:=20111) (F:=Bound05.frame)
        (Or.inr rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=106) (T:=56265) (F:=Bound04.frame)
        (Or.inl rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=146) (T:=65709) (F:=Bound03.frame)
        (Or.inr rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=109) (T:=11849) (F:=Bound02.frame)
        (Or.inl rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=105) (T:=14428) (F:=Bound01.frame)
        (Or.inl rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=83) (T:=11139) (F:=Bound00.frame)
        (Or.inl rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k

#print axioms any_payload
end Tails9
