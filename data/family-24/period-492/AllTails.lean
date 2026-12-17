import Diversity
import Orders7

/-! Fix the length first. Each k-bit payload selects a distinct primitive
word, with one extra letter reserved to prevent a proper power. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace AllTails

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def Free (d : Second.Split 5) (k : Nat) :=
  ∃ (e : Second.Split 5) (T : Nat) (F : Frame), Same (turns d) (turns e) ∧ Diversity.Many e T F 134 k

theorem useBound {d e : Second.Split 5} {w : Word} {T B : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip) (b : Lift.Entry w T F e) (c : Lift.Compatible 5 w)
    (u : ∀ p, FreeTurn.count w p T ≤ B) (l : FreeTurn.limit 5 ≤ B)
    (r : B < w.turns.length) (j : B ≤ 134) (k : Nat) : Free d k := by
  have h := Balance.raw b u l r
  have z : Covers w T 134 := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  exact ⟨e,T,F,(same_iff d e).mpr a,Diversity.many h c (Nat.le_trans l j) z k⟩

theorem any_payload (d : Second.Split 5) (k : Nat) : Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=2-a := by omega
    have b1 : B=3-b := by omega
    have c1 : C=5-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=68) (T:=11762) (F:=Bound00.frame)
        (Or.inr rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=77) (T:=22796) (F:=Bound01.frame)
        (Or.inl rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=75) (T:=18903) (F:=Bound02.frame)
        (Or.inr rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=76) (T:=22228) (F:=Bound03.frame)
        (Or.inr rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=67) (T:=8830) (F:=Bound04.frame)
        (Or.inl rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=98) (T:=57426) (F:=Bound05.frame)
        (Or.inl rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=75) (T:=13178) (F:=Bound06.frame)
        (Or.inr rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=71) (T:=14288) (F:=Bound07.frame)
        (Or.inl rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=114) (T:=49712) (F:=Bound08.frame)
        (Or.inl rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=95) (T:=27936) (F:=Bound09.frame)
        (Or.inr rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=90) (T:=29550) (F:=Bound10.frame)
        (Or.inr rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=82) (T:=28386) (F:=Bound11.frame)
        (Or.inl rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=75) (T:=26135) (F:=Bound12.frame)
        (Or.inr rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=96) (T:=30753) (F:=Bound13.frame)
        (Or.inr rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=112) (T:=55692) (F:=Bound14.frame)
        (Or.inl rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=99) (T:=53285) (F:=Bound15.frame)
        (Or.inl rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=67) (T:=17815) (F:=Bound16.frame)
        (Or.inl rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=94) (T:=22588) (F:=Bound17.frame)
        (Or.inr rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=79) (T:=37676) (F:=Bound18.frame)
        (Or.inl rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=71) (T:=19643) (F:=Bound19.frame)
        (Or.inl rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=84) (T:=22363) (F:=Bound20.frame)
        (Or.inr rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=90) (T:=31661) (F:=Bound21.frame)
        (Or.inl rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=80) (T:=24321) (F:=Bound22.frame)
        (Or.inl rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=88) (T:=33024) (F:=Bound23.frame)
        (Or.inl rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=79) (T:=17803) (F:=Bound24.frame)
        (Or.inr rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=87) (T:=56852) (F:=Bound25.frame)
        (Or.inr rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=81) (T:=19434) (F:=Bound26.frame)
        (Or.inr rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=106) (T:=33313) (F:=Bound27.frame)
        (Or.inl rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=82) (T:=32094) (F:=Bound28.frame)
        (Or.inr rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=72) (T:=21761) (F:=Bound29.frame)
        (Or.inr rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=91) (T:=43636) (F:=Bound30.frame)
        (Or.inl rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=82) (T:=25185) (F:=Bound31.frame)
        (Or.inl rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=134) (T:=120367) (F:=Bound32.frame)
        (Or.inl rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=116) (T:=66854) (F:=Bound33.frame)
        (Or.inl rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=97) (T:=33608) (F:=Bound34.frame)
        (Or.inr rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=93) (T:=34308) (F:=Bound35.frame)
        (Or.inr rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=93) (T:=34308) (F:=Bound35.frame)
        (Or.inl rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=97) (T:=33608) (F:=Bound34.frame)
        (Or.inl rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=116) (T:=66854) (F:=Bound33.frame)
        (Or.inr rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=134) (T:=120367) (F:=Bound32.frame)
        (Or.inr rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=82) (T:=25185) (F:=Bound31.frame)
        (Or.inr rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=91) (T:=43636) (F:=Bound30.frame)
        (Or.inr rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=72) (T:=21761) (F:=Bound29.frame)
        (Or.inl rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=82) (T:=32094) (F:=Bound28.frame)
        (Or.inl rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=106) (T:=33313) (F:=Bound27.frame)
        (Or.inr rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=81) (T:=19434) (F:=Bound26.frame)
        (Or.inl rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=87) (T:=56852) (F:=Bound25.frame)
        (Or.inl rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=79) (T:=17803) (F:=Bound24.frame)
        (Or.inl rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=88) (T:=33024) (F:=Bound23.frame)
        (Or.inr rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=80) (T:=24321) (F:=Bound22.frame)
        (Or.inr rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=90) (T:=31661) (F:=Bound21.frame)
        (Or.inr rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=84) (T:=22363) (F:=Bound20.frame)
        (Or.inl rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=71) (T:=19643) (F:=Bound19.frame)
        (Or.inr rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=79) (T:=37676) (F:=Bound18.frame)
        (Or.inr rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=94) (T:=22588) (F:=Bound17.frame)
        (Or.inl rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=67) (T:=17815) (F:=Bound16.frame)
        (Or.inr rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=99) (T:=53285) (F:=Bound15.frame)
        (Or.inr rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=112) (T:=55692) (F:=Bound14.frame)
        (Or.inr rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=96) (T:=30753) (F:=Bound13.frame)
        (Or.inl rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=75) (T:=26135) (F:=Bound12.frame)
        (Or.inl rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=82) (T:=28386) (F:=Bound11.frame)
        (Or.inr rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=90) (T:=29550) (F:=Bound10.frame)
        (Or.inl rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=95) (T:=27936) (F:=Bound09.frame)
        (Or.inl rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=114) (T:=49712) (F:=Bound08.frame)
        (Or.inr rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=71) (T:=14288) (F:=Bound07.frame)
        (Or.inr rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=75) (T:=13178) (F:=Bound06.frame)
        (Or.inl rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=98) (T:=57426) (F:=Bound05.frame)
        (Or.inr rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=67) (T:=8830) (F:=Bound04.frame)
        (Or.inr rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=76) (T:=22228) (F:=Bound03.frame)
        (Or.inl rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=75) (T:=18903) (F:=Bound02.frame)
        (Or.inl rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=77) (T:=22796) (F:=Bound01.frame)
        (Or.inr rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=68) (T:=11762) (F:=Bound00.frame)
        (Or.inl rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k

#print axioms any_payload
end AllTails
