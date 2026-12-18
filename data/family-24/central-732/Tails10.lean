import Diversity
import Direct10

/-! Fix the length first. Each k-bit payload selects a distinct primitive
word, with one extra letter reserved to prevent a proper power. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Tails10

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def Free (d : Second.Split 8) (k : Nat) :=
  ∃ (e : Second.Split 8) (T : Nat) (F : Frame), Same (turns d) (turns e) ∧ Diversity.Many e T F 174 k

theorem useBound {d e : Second.Split 8} {w : Word} {T B : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip) (b : Lift.Entry w T F e) (c : Lift.Compatible 8 w)
    (u : ∀ p, FreeTurn.count w p T ≤ B) (l : FreeTurn.limit 8 ≤ B)
    (r : B < w.turns.length) (j : B ≤ 174) (k : Nat) : Free d k := by
  have h := Balance.raw b u l r
  have z : Covers w T 174 := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  exact ⟨e,T,F,(same_iff d e).mpr a,Diversity.many h c (Nat.le_trans l j) z k⟩

theorem any_payload (d : Second.Split 8) (k : Nat) : Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=5-a := by omega
    have b1 : B=6-b := by omega
    have c1 : C=8-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=108) (T:=29995) (F:=Bound00.frame)
        (Or.inr rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=106) (T:=19104) (F:=Bound01.frame)
        (Or.inr rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=107) (T:=18393) (F:=Bound02.frame)
        (Or.inr rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=121) (T:=36967) (F:=Bound03.frame)
        (Or.inl rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=134) (T:=37782) (F:=Bound04.frame)
        (Or.inr rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=132) (T:=30473) (F:=Bound05.frame)
        (Or.inl rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=113) (T:=31419) (F:=Bound06.frame)
        (Or.inr rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=95) (T:=27569) (F:=Bound07.frame)
        (Or.inl rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=129) (T:=28846) (F:=Bound08.frame)
        (Or.inl rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=87) (T:=11759) (F:=Bound09.frame)
        (Or.inr rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=99) (T:=13650) (F:=Bound10.frame)
        (Or.inl rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=92) (T:=12801) (F:=Bound11.frame)
        (Or.inr rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=132) (T:=58108) (F:=Bound12.frame)
        (Or.inl rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=103) (T:=33579) (F:=Bound13.frame)
        (Or.inr rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=138) (T:=33153) (F:=Bound14.frame)
        (Or.inl rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=131) (T:=42471) (F:=Bound15.frame)
        (Or.inl rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=99) (T:=22290) (F:=Bound16.frame)
        (Or.inl rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=143) (T:=19987) (F:=Bound17.frame)
        (Or.inl rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=120) (T:=15171) (F:=Bound18.frame)
        (Or.inr rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=109) (T:=23432) (F:=Bound19.frame)
        (Or.inr rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=103) (T:=19523) (F:=Bound20.frame)
        (Or.inl rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=139) (T:=43901) (F:=Bound21.frame)
        (Or.inr rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=126) (T:=27379) (F:=Bound22.frame)
        (Or.inl rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=118) (T:=17079) (F:=Bound23.frame)
        (Or.inr rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=117) (T:=33353) (F:=Bound24.frame)
        (Or.inl rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=127) (T:=27426) (F:=Bound25.frame)
        (Or.inl rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=99) (T:=39276) (F:=Bound26.frame)
        (Or.inr rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=108) (T:=19922) (F:=Bound27.frame)
        (Or.inl rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=114) (T:=17800) (F:=Bound28.frame)
        (Or.inr rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=89) (T:=24675) (F:=Bound29.frame)
        (Or.inl rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=107) (T:=39463) (F:=Bound30.frame)
        (Or.inl rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=128) (T:=20687) (F:=Bound31.frame)
        (Or.inl rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=125) (T:=36157) (F:=Bound32.frame)
        (Or.inl rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=120) (T:=25229) (F:=Bound33.frame)
        (Or.inl rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=105) (T:=21747) (F:=Bound34.frame)
        (Or.inl rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=130) (T:=33060) (F:=Bound35.frame)
        (Or.inl rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound36.split) (w:=Bound36.rule) (B:=103) (T:=23267) (F:=Bound36.frame)
        (Or.inl rfl) Bound36.entered Bound36.prefix_agrees
        Bound36.bounded (by decide) (by rw [Bound36.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound37.split) (w:=Bound37.rule) (B:=116) (T:=22572) (F:=Bound37.frame)
        (Or.inr rfl) Bound37.entered Bound37.prefix_agrees
        Bound37.bounded (by decide) (by rw [Bound37.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound38.split) (w:=Bound38.rule) (B:=90) (T:=15023) (F:=Bound38.frame)
        (Or.inl rfl) Bound38.entered Bound38.prefix_agrees
        Bound38.bounded (by decide) (by rw [Bound38.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound39.split) (w:=Bound39.rule) (B:=113) (T:=30591) (F:=Bound39.frame)
        (Or.inl rfl) Bound39.entered Bound39.prefix_agrees
        Bound39.bounded (by decide) (by rw [Bound39.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound40.split) (w:=Bound40.rule) (B:=144) (T:=46962) (F:=Bound40.frame)
        (Or.inl rfl) Bound40.entered Bound40.prefix_agrees
        Bound40.bounded (by decide) (by rw [Bound40.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound41.split) (w:=Bound41.rule) (B:=145) (T:=40293) (F:=Bound41.frame)
        (Or.inl rfl) Bound41.entered Bound41.prefix_agrees
        Bound41.bounded (by decide) (by rw [Bound41.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound42.split) (w:=Bound42.rule) (B:=127) (T:=33018) (F:=Bound42.frame)
        (Or.inl rfl) Bound42.entered Bound42.prefix_agrees
        Bound42.bounded (by decide) (by rw [Bound42.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound43.split) (w:=Bound43.rule) (B:=108) (T:=27838) (F:=Bound43.frame)
        (Or.inl rfl) Bound43.entered Bound43.prefix_agrees
        Bound43.bounded (by decide) (by rw [Bound43.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound44.split) (w:=Bound44.rule) (B:=107) (T:=19787) (F:=Bound44.frame)
        (Or.inl rfl) Bound44.entered Bound44.prefix_agrees
        Bound44.bounded (by decide) (by rw [Bound44.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound45.split) (w:=Bound45.rule) (B:=127) (T:=17337) (F:=Bound45.frame)
        (Or.inl rfl) Bound45.entered Bound45.prefix_agrees
        Bound45.bounded (by decide) (by rw [Bound45.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound46.split) (w:=Bound46.rule) (B:=129) (T:=19184) (F:=Bound46.frame)
        (Or.inr rfl) Bound46.entered Bound46.prefix_agrees
        Bound46.bounded (by decide) (by rw [Bound46.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound47.split) (w:=Bound47.rule) (B:=139) (T:=31631) (F:=Bound47.frame)
        (Or.inl rfl) Bound47.entered Bound47.prefix_agrees
        Bound47.bounded (by decide) (by rw [Bound47.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound48.split) (w:=Bound48.rule) (B:=115) (T:=37185) (F:=Bound48.frame)
        (Or.inr rfl) Bound48.entered Bound48.prefix_agrees
        Bound48.bounded (by decide) (by rw [Bound48.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound49.split) (w:=Bound49.rule) (B:=125) (T:=33218) (F:=Bound49.frame)
        (Or.inl rfl) Bound49.entered Bound49.prefix_agrees
        Bound49.bounded (by decide) (by rw [Bound49.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound50.split) (w:=Bound50.rule) (B:=163) (T:=40768) (F:=Bound50.frame)
        (Or.inl rfl) Bound50.entered Bound50.prefix_agrees
        Bound50.bounded (by decide) (by rw [Bound50.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound51.split) (w:=Bound51.rule) (B:=118) (T:=35798) (F:=Bound51.frame)
        (Or.inl rfl) Bound51.entered Bound51.prefix_agrees
        Bound51.bounded (by decide) (by rw [Bound51.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound52.split) (w:=Bound52.rule) (B:=110) (T:=16372) (F:=Bound52.frame)
        (Or.inr rfl) Bound52.entered Bound52.prefix_agrees
        Bound52.bounded (by decide) (by rw [Bound52.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound53.split) (w:=Bound53.rule) (B:=104) (T:=28455) (F:=Bound53.frame)
        (Or.inl rfl) Bound53.entered Bound53.prefix_agrees
        Bound53.bounded (by decide) (by rw [Bound53.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound54.split) (w:=Bound54.rule) (B:=118) (T:=37262) (F:=Bound54.frame)
        (Or.inr rfl) Bound54.entered Bound54.prefix_agrees
        Bound54.bounded (by decide) (by rw [Bound54.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound55.split) (w:=Bound55.rule) (B:=127) (T:=18599) (F:=Bound55.frame)
        (Or.inr rfl) Bound55.entered Bound55.prefix_agrees
        Bound55.bounded (by decide) (by rw [Bound55.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound56.split) (w:=Bound56.rule) (B:=94) (T:=16927) (F:=Bound56.frame)
        (Or.inl rfl) Bound56.entered Bound56.prefix_agrees
        Bound56.bounded (by decide) (by rw [Bound56.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound57.split) (w:=Bound57.rule) (B:=129) (T:=81325) (F:=Bound57.frame)
        (Or.inl rfl) Bound57.entered Bound57.prefix_agrees
        Bound57.bounded (by decide) (by rw [Bound57.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound58.split) (w:=Bound58.rule) (B:=127) (T:=39847) (F:=Bound58.frame)
        (Or.inr rfl) Bound58.entered Bound58.prefix_agrees
        Bound58.bounded (by decide) (by rw [Bound58.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound59.split) (w:=Bound59.rule) (B:=129) (T:=28204) (F:=Bound59.frame)
        (Or.inl rfl) Bound59.entered Bound59.prefix_agrees
        Bound59.bounded (by decide) (by rw [Bound59.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound60.split) (w:=Bound60.rule) (B:=131) (T:=37820) (F:=Bound60.frame)
        (Or.inl rfl) Bound60.entered Bound60.prefix_agrees
        Bound60.bounded (by decide) (by rw [Bound60.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound61.split) (w:=Bound61.rule) (B:=106) (T:=25340) (F:=Bound61.frame)
        (Or.inl rfl) Bound61.entered Bound61.prefix_agrees
        Bound61.bounded (by decide) (by rw [Bound61.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound62.split) (w:=Bound62.rule) (B:=103) (T:=28383) (F:=Bound62.frame)
        (Or.inl rfl) Bound62.entered Bound62.prefix_agrees
        Bound62.bounded (by decide) (by rw [Bound62.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound63.split) (w:=Bound63.rule) (B:=94) (T:=11115) (F:=Bound63.frame)
        (Or.inr rfl) Bound63.entered Bound63.prefix_agrees
        Bound63.bounded (by decide) (by rw [Bound63.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound64.split) (w:=Bound64.rule) (B:=103) (T:=18072) (F:=Bound64.frame)
        (Or.inr rfl) Bound64.entered Bound64.prefix_agrees
        Bound64.bounded (by decide) (by rw [Bound64.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound65.split) (w:=Bound65.rule) (B:=117) (T:=32309) (F:=Bound65.frame)
        (Or.inr rfl) Bound65.entered Bound65.prefix_agrees
        Bound65.bounded (by decide) (by rw [Bound65.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound66.split) (w:=Bound66.rule) (B:=169) (T:=47925) (F:=Bound66.frame)
        (Or.inl rfl) Bound66.entered Bound66.prefix_agrees
        Bound66.bounded (by decide) (by rw [Bound66.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound67.split) (w:=Bound67.rule) (B:=143) (T:=31395) (F:=Bound67.frame)
        (Or.inr rfl) Bound67.entered Bound67.prefix_agrees
        Bound67.bounded (by decide) (by rw [Bound67.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound68.split) (w:=Bound68.rule) (B:=143) (T:=31025) (F:=Bound68.frame)
        (Or.inr rfl) Bound68.entered Bound68.prefix_agrees
        Bound68.bounded (by decide) (by rw [Bound68.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound69.split) (w:=Bound69.rule) (B:=116) (T:=19607) (F:=Bound69.frame)
        (Or.inr rfl) Bound69.entered Bound69.prefix_agrees
        Bound69.bounded (by decide) (by rw [Bound69.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound70.split) (w:=Bound70.rule) (B:=121) (T:=29458) (F:=Bound70.frame)
        (Or.inl rfl) Bound70.entered Bound70.prefix_agrees
        Bound70.bounded (by decide) (by rw [Bound70.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound71.split) (w:=Bound71.rule) (B:=91) (T:=21602) (F:=Bound71.frame)
        (Or.inr rfl) Bound71.entered Bound71.prefix_agrees
        Bound71.bounded (by decide) (by rw [Bound71.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound72.split) (w:=Bound72.rule) (B:=90) (T:=12139) (F:=Bound72.frame)
        (Or.inr rfl) Bound72.entered Bound72.prefix_agrees
        Bound72.bounded (by decide) (by rw [Bound72.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound73.split) (w:=Bound73.rule) (B:=114) (T:=15883) (F:=Bound73.frame)
        (Or.inr rfl) Bound73.entered Bound73.prefix_agrees
        Bound73.bounded (by decide) (by rw [Bound73.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound74.split) (w:=Bound74.rule) (B:=128) (T:=41547) (F:=Bound74.frame)
        (Or.inl rfl) Bound74.entered Bound74.prefix_agrees
        Bound74.bounded (by decide) (by rw [Bound74.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound75.split) (w:=Bound75.rule) (B:=174) (T:=50402) (F:=Bound75.frame)
        (Or.inr rfl) Bound75.entered Bound75.prefix_agrees
        Bound75.bounded (by decide) (by rw [Bound75.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound76.split) (w:=Bound76.rule) (B:=120) (T:=13905) (F:=Bound76.frame)
        (Or.inr rfl) Bound76.entered Bound76.prefix_agrees
        Bound76.bounded (by decide) (by rw [Bound76.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound77.split) (w:=Bound77.rule) (B:=168) (T:=64199) (F:=Bound77.frame)
        (Or.inr rfl) Bound77.entered Bound77.prefix_agrees
        Bound77.bounded (by decide) (by rw [Bound77.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound78.split) (w:=Bound78.rule) (B:=133) (T:=43090) (F:=Bound78.frame)
        (Or.inl rfl) Bound78.entered Bound78.prefix_agrees
        Bound78.bounded (by decide) (by rw [Bound78.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound79.split) (w:=Bound79.rule) (B:=106) (T:=31120) (F:=Bound79.frame)
        (Or.inl rfl) Bound79.entered Bound79.prefix_agrees
        Bound79.bounded (by decide) (by rw [Bound79.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound80.split) (w:=Bound80.rule) (B:=123) (T:=27255) (F:=Bound80.frame)
        (Or.inl rfl) Bound80.entered Bound80.prefix_agrees
        Bound80.bounded (by decide) (by rw [Bound80.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound81.split) (w:=Bound81.rule) (B:=98) (T:=11079) (F:=Bound81.frame)
        (Or.inr rfl) Bound81.entered Bound81.prefix_agrees
        Bound81.bounded (by decide) (by rw [Bound81.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound82.split) (w:=Bound82.rule) (B:=137) (T:=19263) (F:=Bound82.frame)
        (Or.inr rfl) Bound82.entered Bound82.prefix_agrees
        Bound82.bounded (by decide) (by rw [Bound82.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound83.split) (w:=Bound83.rule) (B:=142) (T:=23461) (F:=Bound83.frame)
        (Or.inl rfl) Bound83.entered Bound83.prefix_agrees
        Bound83.bounded (by decide) (by rw [Bound83.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound84.split) (w:=Bound84.rule) (B:=150) (T:=31089) (F:=Bound84.frame)
        (Or.inr rfl) Bound84.entered Bound84.prefix_agrees
        Bound84.bounded (by decide) (by rw [Bound84.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound85.split) (w:=Bound85.rule) (B:=154) (T:=23435) (F:=Bound85.frame)
        (Or.inl rfl) Bound85.entered Bound85.prefix_agrees
        Bound85.bounded (by decide) (by rw [Bound85.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound86.split) (w:=Bound86.rule) (B:=123) (T:=49608) (F:=Bound86.frame)
        (Or.inr rfl) Bound86.entered Bound86.prefix_agrees
        Bound86.bounded (by decide) (by rw [Bound86.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound87.split) (w:=Bound87.rule) (B:=120) (T:=23571) (F:=Bound87.frame)
        (Or.inr rfl) Bound87.entered Bound87.prefix_agrees
        Bound87.bounded (by decide) (by rw [Bound87.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound88.split) (w:=Bound88.rule) (B:=113) (T:=19874) (F:=Bound88.frame)
        (Or.inr rfl) Bound88.entered Bound88.prefix_agrees
        Bound88.bounded (by decide) (by rw [Bound88.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound89.split) (w:=Bound89.rule) (B:=118) (T:=20599) (F:=Bound89.frame)
        (Or.inl rfl) Bound89.entered Bound89.prefix_agrees
        Bound89.bounded (by decide) (by rw [Bound89.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound90.split) (w:=Bound90.rule) (B:=111) (T:=38338) (F:=Bound90.frame)
        (Or.inl rfl) Bound90.entered Bound90.prefix_agrees
        Bound90.bounded (by decide) (by rw [Bound90.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound91.split) (w:=Bound91.rule) (B:=133) (T:=39974) (F:=Bound91.frame)
        (Or.inl rfl) Bound91.entered Bound91.prefix_agrees
        Bound91.bounded (by decide) (by rw [Bound91.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound92.split) (w:=Bound92.rule) (B:=104) (T:=24795) (F:=Bound92.frame)
        (Or.inl rfl) Bound92.entered Bound92.prefix_agrees
        Bound92.bounded (by decide) (by rw [Bound92.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound93.split) (w:=Bound93.rule) (B:=119) (T:=43802) (F:=Bound93.frame)
        (Or.inl rfl) Bound93.entered Bound93.prefix_agrees
        Bound93.bounded (by decide) (by rw [Bound93.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound94.split) (w:=Bound94.rule) (B:=127) (T:=40627) (F:=Bound94.frame)
        (Or.inr rfl) Bound94.entered Bound94.prefix_agrees
        Bound94.bounded (by decide) (by rw [Bound94.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound95.split) (w:=Bound95.rule) (B:=164) (T:=68898) (F:=Bound95.frame)
        (Or.inr rfl) Bound95.entered Bound95.prefix_agrees
        Bound95.bounded (by decide) (by rw [Bound95.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound96.split) (w:=Bound96.rule) (B:=119) (T:=40837) (F:=Bound96.frame)
        (Or.inr rfl) Bound96.entered Bound96.prefix_agrees
        Bound96.bounded (by decide) (by rw [Bound96.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound97.split) (w:=Bound97.rule) (B:=111) (T:=31345) (F:=Bound97.frame)
        (Or.inl rfl) Bound97.entered Bound97.prefix_agrees
        Bound97.bounded (by decide) (by rw [Bound97.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound98.split) (w:=Bound98.rule) (B:=114) (T:=15846) (F:=Bound98.frame)
        (Or.inr rfl) Bound98.entered Bound98.prefix_agrees
        Bound98.bounded (by decide) (by rw [Bound98.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound99.split) (w:=Bound99.rule) (B:=91) (T:=20511) (F:=Bound99.frame)
        (Or.inr rfl) Bound99.entered Bound99.prefix_agrees
        Bound99.bounded (by decide) (by rw [Bound99.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound100.split) (w:=Bound100.rule) (B:=114) (T:=21171) (F:=Bound100.frame)
        (Or.inr rfl) Bound100.entered Bound100.prefix_agrees
        Bound100.bounded (by decide) (by rw [Bound100.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound101.split) (w:=Bound101.rule) (B:=149) (T:=27137) (F:=Bound101.frame)
        (Or.inl rfl) Bound101.entered Bound101.prefix_agrees
        Bound101.bounded (by decide) (by rw [Bound101.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound102.split) (w:=Bound102.rule) (B:=164) (T:=47499) (F:=Bound102.frame)
        (Or.inl rfl) Bound102.entered Bound102.prefix_agrees
        Bound102.bounded (by decide) (by rw [Bound102.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound103.split) (w:=Bound103.rule) (B:=159) (T:=37341) (F:=Bound103.frame)
        (Or.inl rfl) Bound103.entered Bound103.prefix_agrees
        Bound103.bounded (by decide) (by rw [Bound103.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound104.split) (w:=Bound104.rule) (B:=128) (T:=21551) (F:=Bound104.frame)
        (Or.inr rfl) Bound104.entered Bound104.prefix_agrees
        Bound104.bounded (by decide) (by rw [Bound104.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound105.split) (w:=Bound105.rule) (B:=121) (T:=31779) (F:=Bound105.frame)
        (Or.inr rfl) Bound105.entered Bound105.prefix_agrees
        Bound105.bounded (by decide) (by rw [Bound105.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound106.split) (w:=Bound106.rule) (B:=124) (T:=41704) (F:=Bound106.frame)
        (Or.inr rfl) Bound106.entered Bound106.prefix_agrees
        Bound106.bounded (by decide) (by rw [Bound106.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound107.split) (w:=Bound107.rule) (B:=132) (T:=28553) (F:=Bound107.frame)
        (Or.inl rfl) Bound107.entered Bound107.prefix_agrees
        Bound107.bounded (by decide) (by rw [Bound107.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound108.split) (w:=Bound108.rule) (B:=121) (T:=27264) (F:=Bound108.frame)
        (Or.inl rfl) Bound108.entered Bound108.prefix_agrees
        Bound108.bounded (by decide) (by rw [Bound108.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound109.split) (w:=Bound109.rule) (B:=123) (T:=24572) (F:=Bound109.frame)
        (Or.inr rfl) Bound109.entered Bound109.prefix_agrees
        Bound109.bounded (by decide) (by rw [Bound109.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound110.split) (w:=Bound110.rule) (B:=135) (T:=27773) (F:=Bound110.frame)
        (Or.inr rfl) Bound110.entered Bound110.prefix_agrees
        Bound110.bounded (by decide) (by rw [Bound110.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound111.split) (w:=Bound111.rule) (B:=162) (T:=58509) (F:=Bound111.frame)
        (Or.inr rfl) Bound111.entered Bound111.prefix_agrees
        Bound111.bounded (by decide) (by rw [Bound111.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound112.split) (w:=Bound112.rule) (B:=104) (T:=12661) (F:=Bound112.frame)
        (Or.inr rfl) Bound112.entered Bound112.prefix_agrees
        Bound112.bounded (by decide) (by rw [Bound112.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound113.split) (w:=Bound113.rule) (B:=125) (T:=33511) (F:=Bound113.frame)
        (Or.inr rfl) Bound113.entered Bound113.prefix_agrees
        Bound113.bounded (by decide) (by rw [Bound113.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound114.split) (w:=Bound114.rule) (B:=141) (T:=40347) (F:=Bound114.frame)
        (Or.inr rfl) Bound114.entered Bound114.prefix_agrees
        Bound114.bounded (by decide) (by rw [Bound114.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound115.split) (w:=Bound115.rule) (B:=100) (T:=14454) (F:=Bound115.frame)
        (Or.inr rfl) Bound115.entered Bound115.prefix_agrees
        Bound115.bounded (by decide) (by rw [Bound115.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound116.split) (w:=Bound116.rule) (B:=84) (T:=19403) (F:=Bound116.frame)
        (Or.inl rfl) Bound116.entered Bound116.prefix_agrees
        Bound116.bounded (by decide) (by rw [Bound116.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound117.split) (w:=Bound117.rule) (B:=119) (T:=41626) (F:=Bound117.frame)
        (Or.inl rfl) Bound117.entered Bound117.prefix_agrees
        Bound117.bounded (by decide) (by rw [Bound117.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound118.split) (w:=Bound118.rule) (B:=120) (T:=20870) (F:=Bound118.frame)
        (Or.inl rfl) Bound118.entered Bound118.prefix_agrees
        Bound118.bounded (by decide) (by rw [Bound118.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound119.split) (w:=Bound119.rule) (B:=138) (T:=36586) (F:=Bound119.frame)
        (Or.inr rfl) Bound119.entered Bound119.prefix_agrees
        Bound119.bounded (by decide) (by rw [Bound119.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound120.split) (w:=Bound120.rule) (B:=160) (T:=38437) (F:=Bound120.frame)
        (Or.inr rfl) Bound120.entered Bound120.prefix_agrees
        Bound120.bounded (by decide) (by rw [Bound120.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound121.split) (w:=Bound121.rule) (B:=107) (T:=19565) (F:=Bound121.frame)
        (Or.inl rfl) Bound121.entered Bound121.prefix_agrees
        Bound121.bounded (by decide) (by rw [Bound121.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound122.split) (w:=Bound122.rule) (B:=142) (T:=40541) (F:=Bound122.frame)
        (Or.inl rfl) Bound122.entered Bound122.prefix_agrees
        Bound122.bounded (by decide) (by rw [Bound122.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound123.split) (w:=Bound123.rule) (B:=93) (T:=30246) (F:=Bound123.frame)
        (Or.inr rfl) Bound123.entered Bound123.prefix_agrees
        Bound123.bounded (by decide) (by rw [Bound123.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound124.split) (w:=Bound124.rule) (B:=100) (T:=25595) (F:=Bound124.frame)
        (Or.inl rfl) Bound124.entered Bound124.prefix_agrees
        Bound124.bounded (by decide) (by rw [Bound124.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound125.split) (w:=Bound125.rule) (B:=119) (T:=30219) (F:=Bound125.frame)
        (Or.inl rfl) Bound125.entered Bound125.prefix_agrees
        Bound125.bounded (by decide) (by rw [Bound125.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound126.split) (w:=Bound126.rule) (B:=95) (T:=23643) (F:=Bound126.frame)
        (Or.inr rfl) Bound126.entered Bound126.prefix_agrees
        Bound126.bounded (by decide) (by rw [Bound126.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound127.split) (w:=Bound127.rule) (B:=92) (T:=24637) (F:=Bound127.frame)
        (Or.inr rfl) Bound127.entered Bound127.prefix_agrees
        Bound127.bounded (by decide) (by rw [Bound127.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound128.split) (w:=Bound128.rule) (B:=143) (T:=37656) (F:=Bound128.frame)
        (Or.inr rfl) Bound128.entered Bound128.prefix_agrees
        Bound128.bounded (by decide) (by rw [Bound128.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound129.split) (w:=Bound129.rule) (B:=135) (T:=55434) (F:=Bound129.frame)
        (Or.inr rfl) Bound129.entered Bound129.prefix_agrees
        Bound129.bounded (by decide) (by rw [Bound129.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound130.split) (w:=Bound130.rule) (B:=101) (T:=14141) (F:=Bound130.frame)
        (Or.inr rfl) Bound130.entered Bound130.prefix_agrees
        Bound130.bounded (by decide) (by rw [Bound130.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound131.split) (w:=Bound131.rule) (B:=107) (T:=27683) (F:=Bound131.frame)
        (Or.inr rfl) Bound131.entered Bound131.prefix_agrees
        Bound131.bounded (by decide) (by rw [Bound131.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound132.split) (w:=Bound132.rule) (B:=114) (T:=35321) (F:=Bound132.frame)
        (Or.inl rfl) Bound132.entered Bound132.prefix_agrees
        Bound132.bounded (by decide) (by rw [Bound132.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound133.split) (w:=Bound133.rule) (B:=115) (T:=20920) (F:=Bound133.frame)
        (Or.inl rfl) Bound133.entered Bound133.prefix_agrees
        Bound133.bounded (by decide) (by rw [Bound133.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound134.split) (w:=Bound134.rule) (B:=96) (T:=23655) (F:=Bound134.frame)
        (Or.inr rfl) Bound134.entered Bound134.prefix_agrees
        Bound134.bounded (by decide) (by rw [Bound134.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound135.split) (w:=Bound135.rule) (B:=80) (T:=10807) (F:=Bound135.frame)
        (Or.inr rfl) Bound135.entered Bound135.prefix_agrees
        Bound135.bounded (by decide) (by rw [Bound135.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound136.split) (w:=Bound136.rule) (B:=109) (T:=12587) (F:=Bound136.frame)
        (Or.inr rfl) Bound136.entered Bound136.prefix_agrees
        Bound136.bounded (by decide) (by rw [Bound136.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound137.split) (w:=Bound137.rule) (B:=109) (T:=17381) (F:=Bound137.frame)
        (Or.inr rfl) Bound137.entered Bound137.prefix_agrees
        Bound137.bounded (by decide) (by rw [Bound137.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound138.split) (w:=Bound138.rule) (B:=121) (T:=39040) (F:=Bound138.frame)
        (Or.inr rfl) Bound138.entered Bound138.prefix_agrees
        Bound138.bounded (by decide) (by rw [Bound138.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound139.split) (w:=Bound139.rule) (B:=143) (T:=37325) (F:=Bound139.frame)
        (Or.inr rfl) Bound139.entered Bound139.prefix_agrees
        Bound139.bounded (by decide) (by rw [Bound139.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound140.split) (w:=Bound140.rule) (B:=129) (T:=42255) (F:=Bound140.frame)
        (Or.inr rfl) Bound140.entered Bound140.prefix_agrees
        Bound140.bounded (by decide) (by rw [Bound140.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound141.split) (w:=Bound141.rule) (B:=115) (T:=30603) (F:=Bound141.frame)
        (Or.inr rfl) Bound141.entered Bound141.prefix_agrees
        Bound141.bounded (by decide) (by rw [Bound141.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound142.split) (w:=Bound142.rule) (B:=119) (T:=29082) (F:=Bound142.frame)
        (Or.inr rfl) Bound142.entered Bound142.prefix_agrees
        Bound142.bounded (by decide) (by rw [Bound142.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound143.split) (w:=Bound143.rule) (B:=113) (T:=17971) (F:=Bound143.frame)
        (Or.inl rfl) Bound143.entered Bound143.prefix_agrees
        Bound143.bounded (by decide) (by rw [Bound143.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound144.split) (w:=Bound144.rule) (B:=86) (T:=14483) (F:=Bound144.frame)
        (Or.inr rfl) Bound144.entered Bound144.prefix_agrees
        Bound144.bounded (by decide) (by rw [Bound144.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound145.split) (w:=Bound145.rule) (B:=99) (T:=15564) (F:=Bound145.frame)
        (Or.inl rfl) Bound145.entered Bound145.prefix_agrees
        Bound145.bounded (by decide) (by rw [Bound145.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound146.split) (w:=Bound146.rule) (B:=101) (T:=26781) (F:=Bound146.frame)
        (Or.inr rfl) Bound146.entered Bound146.prefix_agrees
        Bound146.bounded (by decide) (by rw [Bound146.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound147.split) (w:=Bound147.rule) (B:=162) (T:=40522) (F:=Bound147.frame)
        (Or.inr rfl) Bound147.entered Bound147.prefix_agrees
        Bound147.bounded (by decide) (by rw [Bound147.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound148.split) (w:=Bound148.rule) (B:=101) (T:=18093) (F:=Bound148.frame)
        (Or.inr rfl) Bound148.entered Bound148.prefix_agrees
        Bound148.bounded (by decide) (by rw [Bound148.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound149.split) (w:=Bound149.rule) (B:=124) (T:=26065) (F:=Bound149.frame)
        (Or.inr rfl) Bound149.entered Bound149.prefix_agrees
        Bound149.bounded (by decide) (by rw [Bound149.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound150.split) (w:=Bound150.rule) (B:=97) (T:=17795) (F:=Bound150.frame)
        (Or.inr rfl) Bound150.entered Bound150.prefix_agrees
        Bound150.bounded (by decide) (by rw [Bound150.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound151.split) (w:=Bound151.rule) (B:=96) (T:=19171) (F:=Bound151.frame)
        (Or.inr rfl) Bound151.entered Bound151.prefix_agrees
        Bound151.bounded (by decide) (by rw [Bound151.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound152.split) (w:=Bound152.rule) (B:=93) (T:=12199) (F:=Bound152.frame)
        (Or.inl rfl) Bound152.entered Bound152.prefix_agrees
        Bound152.bounded (by decide) (by rw [Bound152.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound153.split) (w:=Bound153.rule) (B:=89) (T:=14291) (F:=Bound153.frame)
        (Or.inr rfl) Bound153.entered Bound153.prefix_agrees
        Bound153.bounded (by decide) (by rw [Bound153.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound154.split) (w:=Bound154.rule) (B:=101) (T:=36546) (F:=Bound154.frame)
        (Or.inl rfl) Bound154.entered Bound154.prefix_agrees
        Bound154.bounded (by decide) (by rw [Bound154.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound155.split) (w:=Bound155.rule) (B:=103) (T:=21307) (F:=Bound155.frame)
        (Or.inl rfl) Bound155.entered Bound155.prefix_agrees
        Bound155.bounded (by decide) (by rw [Bound155.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound156.split) (w:=Bound156.rule) (B:=105) (T:=16857) (F:=Bound156.frame)
        (Or.inr rfl) Bound156.entered Bound156.prefix_agrees
        Bound156.bounded (by decide) (by rw [Bound156.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound157.split) (w:=Bound157.rule) (B:=137) (T:=39715) (F:=Bound157.frame)
        (Or.inl rfl) Bound157.entered Bound157.prefix_agrees
        Bound157.bounded (by decide) (by rw [Bound157.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound158.split) (w:=Bound158.rule) (B:=169) (T:=40976) (F:=Bound158.frame)
        (Or.inl rfl) Bound158.entered Bound158.prefix_agrees
        Bound158.bounded (by decide) (by rw [Bound158.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound159.split) (w:=Bound159.rule) (B:=113) (T:=13147) (F:=Bound159.frame)
        (Or.inr rfl) Bound159.entered Bound159.prefix_agrees
        Bound159.bounded (by decide) (by rw [Bound159.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound160.split) (w:=Bound160.rule) (B:=92) (T:=15008) (F:=Bound160.frame)
        (Or.inl rfl) Bound160.entered Bound160.prefix_agrees
        Bound160.bounded (by decide) (by rw [Bound160.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound161.split) (w:=Bound161.rule) (B:=114) (T:=18403) (F:=Bound161.frame)
        (Or.inl rfl) Bound161.entered Bound161.prefix_agrees
        Bound161.bounded (by decide) (by rw [Bound161.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound162.split) (w:=Bound162.rule) (B:=94) (T:=14775) (F:=Bound162.frame)
        (Or.inr rfl) Bound162.entered Bound162.prefix_agrees
        Bound162.bounded (by decide) (by rw [Bound162.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound163.split) (w:=Bound163.rule) (B:=125) (T:=25907) (F:=Bound163.frame)
        (Or.inl rfl) Bound163.entered Bound163.prefix_agrees
        Bound163.bounded (by decide) (by rw [Bound163.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound164.split) (w:=Bound164.rule) (B:=104) (T:=22127) (F:=Bound164.frame)
        (Or.inl rfl) Bound164.entered Bound164.prefix_agrees
        Bound164.bounded (by decide) (by rw [Bound164.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound165.split) (w:=Bound165.rule) (B:=89) (T:=12457) (F:=Bound165.frame)
        (Or.inr rfl) Bound165.entered Bound165.prefix_agrees
        Bound165.bounded (by decide) (by rw [Bound165.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound166.split) (w:=Bound166.rule) (B:=124) (T:=14909) (F:=Bound166.frame)
        (Or.inr rfl) Bound166.entered Bound166.prefix_agrees
        Bound166.bounded (by decide) (by rw [Bound166.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound167.split) (w:=Bound167.rule) (B:=163) (T:=102052) (F:=Bound167.frame)
        (Or.inl rfl) Bound167.entered Bound167.prefix_agrees
        Bound167.bounded (by decide) (by rw [Bound167.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound168.split) (w:=Bound168.rule) (B:=115) (T:=26575) (F:=Bound168.frame)
        (Or.inr rfl) Bound168.entered Bound168.prefix_agrees
        Bound168.bounded (by decide) (by rw [Bound168.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound169.split) (w:=Bound169.rule) (B:=110) (T:=15976) (F:=Bound169.frame)
        (Or.inl rfl) Bound169.entered Bound169.prefix_agrees
        Bound169.bounded (by decide) (by rw [Bound169.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound170.split) (w:=Bound170.rule) (B:=96) (T:=14007) (F:=Bound170.frame)
        (Or.inl rfl) Bound170.entered Bound170.prefix_agrees
        Bound170.bounded (by decide) (by rw [Bound170.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound171.split) (w:=Bound171.rule) (B:=129) (T:=25504) (F:=Bound171.frame)
        (Or.inl rfl) Bound171.entered Bound171.prefix_agrees
        Bound171.bounded (by decide) (by rw [Bound171.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound172.split) (w:=Bound172.rule) (B:=104) (T:=26555) (F:=Bound172.frame)
        (Or.inl rfl) Bound172.entered Bound172.prefix_agrees
        Bound172.bounded (by decide) (by rw [Bound172.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound173.split) (w:=Bound173.rule) (B:=95) (T:=19547) (F:=Bound173.frame)
        (Or.inl rfl) Bound173.entered Bound173.prefix_agrees
        Bound173.bounded (by decide) (by rw [Bound173.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound174.split) (w:=Bound174.rule) (B:=138) (T:=46855) (F:=Bound174.frame)
        (Or.inl rfl) Bound174.entered Bound174.prefix_agrees
        Bound174.bounded (by decide) (by rw [Bound174.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound175.split) (w:=Bound175.rule) (B:=111) (T:=10965) (F:=Bound175.frame)
        (Or.inr rfl) Bound175.entered Bound175.prefix_agrees
        Bound175.bounded (by decide) (by rw [Bound175.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound176.split) (w:=Bound176.rule) (B:=142) (T:=50560) (F:=Bound176.frame)
        (Or.inl rfl) Bound176.entered Bound176.prefix_agrees
        Bound176.bounded (by decide) (by rw [Bound176.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound177.split) (w:=Bound177.rule) (B:=165) (T:=51677) (F:=Bound177.frame)
        (Or.inr rfl) Bound177.entered Bound177.prefix_agrees
        Bound177.bounded (by decide) (by rw [Bound177.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound178.split) (w:=Bound178.rule) (B:=105) (T:=18512) (F:=Bound178.frame)
        (Or.inl rfl) Bound178.entered Bound178.prefix_agrees
        Bound178.bounded (by decide) (by rw [Bound178.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound179.split) (w:=Bound179.rule) (B:=88) (T:=10955) (F:=Bound179.frame)
        (Or.inl rfl) Bound179.entered Bound179.prefix_agrees
        Bound179.bounded (by decide) (by rw [Bound179.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound180.split) (w:=Bound180.rule) (B:=101) (T:=19168) (F:=Bound180.frame)
        (Or.inl rfl) Bound180.entered Bound180.prefix_agrees
        Bound180.bounded (by decide) (by rw [Bound180.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound181.split) (w:=Bound181.rule) (B:=98) (T:=25733) (F:=Bound181.frame)
        (Or.inl rfl) Bound181.entered Bound181.prefix_agrees
        Bound181.bounded (by decide) (by rw [Bound181.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound182.split) (w:=Bound182.rule) (B:=126) (T:=27038) (F:=Bound182.frame)
        (Or.inl rfl) Bound182.entered Bound182.prefix_agrees
        Bound182.bounded (by decide) (by rw [Bound182.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound183.split) (w:=Bound183.rule) (B:=113) (T:=14459) (F:=Bound183.frame)
        (Or.inl rfl) Bound183.entered Bound183.prefix_agrees
        Bound183.bounded (by decide) (by rw [Bound183.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound184.split) (w:=Bound184.rule) (B:=111) (T:=18667) (F:=Bound184.frame)
        (Or.inr rfl) Bound184.entered Bound184.prefix_agrees
        Bound184.bounded (by decide) (by rw [Bound184.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound185.split) (w:=Bound185.rule) (B:=136) (T:=36422) (F:=Bound185.frame)
        (Or.inr rfl) Bound185.entered Bound185.prefix_agrees
        Bound185.bounded (by decide) (by rw [Bound185.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound186.split) (w:=Bound186.rule) (B:=118) (T:=29489) (F:=Bound186.frame)
        (Or.inl rfl) Bound186.entered Bound186.prefix_agrees
        Bound186.bounded (by decide) (by rw [Bound186.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound187.split) (w:=Bound187.rule) (B:=97) (T:=14136) (F:=Bound187.frame)
        (Or.inl rfl) Bound187.entered Bound187.prefix_agrees
        Bound187.bounded (by decide) (by rw [Bound187.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound188.split) (w:=Bound188.rule) (B:=94) (T:=15649) (F:=Bound188.frame)
        (Or.inr rfl) Bound188.entered Bound188.prefix_agrees
        Bound188.bounded (by decide) (by rw [Bound188.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound188.split) (w:=Bound188.rule) (B:=94) (T:=15649) (F:=Bound188.frame)
        (Or.inl rfl) Bound188.entered Bound188.prefix_agrees
        Bound188.bounded (by decide) (by rw [Bound188.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound187.split) (w:=Bound187.rule) (B:=97) (T:=14136) (F:=Bound187.frame)
        (Or.inr rfl) Bound187.entered Bound187.prefix_agrees
        Bound187.bounded (by decide) (by rw [Bound187.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound186.split) (w:=Bound186.rule) (B:=118) (T:=29489) (F:=Bound186.frame)
        (Or.inr rfl) Bound186.entered Bound186.prefix_agrees
        Bound186.bounded (by decide) (by rw [Bound186.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound185.split) (w:=Bound185.rule) (B:=136) (T:=36422) (F:=Bound185.frame)
        (Or.inl rfl) Bound185.entered Bound185.prefix_agrees
        Bound185.bounded (by decide) (by rw [Bound185.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound184.split) (w:=Bound184.rule) (B:=111) (T:=18667) (F:=Bound184.frame)
        (Or.inl rfl) Bound184.entered Bound184.prefix_agrees
        Bound184.bounded (by decide) (by rw [Bound184.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound183.split) (w:=Bound183.rule) (B:=113) (T:=14459) (F:=Bound183.frame)
        (Or.inr rfl) Bound183.entered Bound183.prefix_agrees
        Bound183.bounded (by decide) (by rw [Bound183.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound182.split) (w:=Bound182.rule) (B:=126) (T:=27038) (F:=Bound182.frame)
        (Or.inr rfl) Bound182.entered Bound182.prefix_agrees
        Bound182.bounded (by decide) (by rw [Bound182.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound181.split) (w:=Bound181.rule) (B:=98) (T:=25733) (F:=Bound181.frame)
        (Or.inr rfl) Bound181.entered Bound181.prefix_agrees
        Bound181.bounded (by decide) (by rw [Bound181.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound180.split) (w:=Bound180.rule) (B:=101) (T:=19168) (F:=Bound180.frame)
        (Or.inr rfl) Bound180.entered Bound180.prefix_agrees
        Bound180.bounded (by decide) (by rw [Bound180.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound179.split) (w:=Bound179.rule) (B:=88) (T:=10955) (F:=Bound179.frame)
        (Or.inr rfl) Bound179.entered Bound179.prefix_agrees
        Bound179.bounded (by decide) (by rw [Bound179.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound178.split) (w:=Bound178.rule) (B:=105) (T:=18512) (F:=Bound178.frame)
        (Or.inr rfl) Bound178.entered Bound178.prefix_agrees
        Bound178.bounded (by decide) (by rw [Bound178.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound177.split) (w:=Bound177.rule) (B:=165) (T:=51677) (F:=Bound177.frame)
        (Or.inl rfl) Bound177.entered Bound177.prefix_agrees
        Bound177.bounded (by decide) (by rw [Bound177.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound176.split) (w:=Bound176.rule) (B:=142) (T:=50560) (F:=Bound176.frame)
        (Or.inr rfl) Bound176.entered Bound176.prefix_agrees
        Bound176.bounded (by decide) (by rw [Bound176.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound175.split) (w:=Bound175.rule) (B:=111) (T:=10965) (F:=Bound175.frame)
        (Or.inl rfl) Bound175.entered Bound175.prefix_agrees
        Bound175.bounded (by decide) (by rw [Bound175.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound174.split) (w:=Bound174.rule) (B:=138) (T:=46855) (F:=Bound174.frame)
        (Or.inr rfl) Bound174.entered Bound174.prefix_agrees
        Bound174.bounded (by decide) (by rw [Bound174.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound173.split) (w:=Bound173.rule) (B:=95) (T:=19547) (F:=Bound173.frame)
        (Or.inr rfl) Bound173.entered Bound173.prefix_agrees
        Bound173.bounded (by decide) (by rw [Bound173.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound172.split) (w:=Bound172.rule) (B:=104) (T:=26555) (F:=Bound172.frame)
        (Or.inr rfl) Bound172.entered Bound172.prefix_agrees
        Bound172.bounded (by decide) (by rw [Bound172.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound171.split) (w:=Bound171.rule) (B:=129) (T:=25504) (F:=Bound171.frame)
        (Or.inr rfl) Bound171.entered Bound171.prefix_agrees
        Bound171.bounded (by decide) (by rw [Bound171.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound170.split) (w:=Bound170.rule) (B:=96) (T:=14007) (F:=Bound170.frame)
        (Or.inr rfl) Bound170.entered Bound170.prefix_agrees
        Bound170.bounded (by decide) (by rw [Bound170.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound169.split) (w:=Bound169.rule) (B:=110) (T:=15976) (F:=Bound169.frame)
        (Or.inr rfl) Bound169.entered Bound169.prefix_agrees
        Bound169.bounded (by decide) (by rw [Bound169.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound168.split) (w:=Bound168.rule) (B:=115) (T:=26575) (F:=Bound168.frame)
        (Or.inl rfl) Bound168.entered Bound168.prefix_agrees
        Bound168.bounded (by decide) (by rw [Bound168.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound167.split) (w:=Bound167.rule) (B:=163) (T:=102052) (F:=Bound167.frame)
        (Or.inr rfl) Bound167.entered Bound167.prefix_agrees
        Bound167.bounded (by decide) (by rw [Bound167.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound166.split) (w:=Bound166.rule) (B:=124) (T:=14909) (F:=Bound166.frame)
        (Or.inl rfl) Bound166.entered Bound166.prefix_agrees
        Bound166.bounded (by decide) (by rw [Bound166.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound165.split) (w:=Bound165.rule) (B:=89) (T:=12457) (F:=Bound165.frame)
        (Or.inl rfl) Bound165.entered Bound165.prefix_agrees
        Bound165.bounded (by decide) (by rw [Bound165.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound164.split) (w:=Bound164.rule) (B:=104) (T:=22127) (F:=Bound164.frame)
        (Or.inr rfl) Bound164.entered Bound164.prefix_agrees
        Bound164.bounded (by decide) (by rw [Bound164.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound163.split) (w:=Bound163.rule) (B:=125) (T:=25907) (F:=Bound163.frame)
        (Or.inr rfl) Bound163.entered Bound163.prefix_agrees
        Bound163.bounded (by decide) (by rw [Bound163.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound162.split) (w:=Bound162.rule) (B:=94) (T:=14775) (F:=Bound162.frame)
        (Or.inl rfl) Bound162.entered Bound162.prefix_agrees
        Bound162.bounded (by decide) (by rw [Bound162.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound161.split) (w:=Bound161.rule) (B:=114) (T:=18403) (F:=Bound161.frame)
        (Or.inr rfl) Bound161.entered Bound161.prefix_agrees
        Bound161.bounded (by decide) (by rw [Bound161.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound160.split) (w:=Bound160.rule) (B:=92) (T:=15008) (F:=Bound160.frame)
        (Or.inr rfl) Bound160.entered Bound160.prefix_agrees
        Bound160.bounded (by decide) (by rw [Bound160.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound159.split) (w:=Bound159.rule) (B:=113) (T:=13147) (F:=Bound159.frame)
        (Or.inl rfl) Bound159.entered Bound159.prefix_agrees
        Bound159.bounded (by decide) (by rw [Bound159.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound158.split) (w:=Bound158.rule) (B:=169) (T:=40976) (F:=Bound158.frame)
        (Or.inr rfl) Bound158.entered Bound158.prefix_agrees
        Bound158.bounded (by decide) (by rw [Bound158.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound157.split) (w:=Bound157.rule) (B:=137) (T:=39715) (F:=Bound157.frame)
        (Or.inr rfl) Bound157.entered Bound157.prefix_agrees
        Bound157.bounded (by decide) (by rw [Bound157.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound156.split) (w:=Bound156.rule) (B:=105) (T:=16857) (F:=Bound156.frame)
        (Or.inl rfl) Bound156.entered Bound156.prefix_agrees
        Bound156.bounded (by decide) (by rw [Bound156.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound155.split) (w:=Bound155.rule) (B:=103) (T:=21307) (F:=Bound155.frame)
        (Or.inr rfl) Bound155.entered Bound155.prefix_agrees
        Bound155.bounded (by decide) (by rw [Bound155.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound154.split) (w:=Bound154.rule) (B:=101) (T:=36546) (F:=Bound154.frame)
        (Or.inr rfl) Bound154.entered Bound154.prefix_agrees
        Bound154.bounded (by decide) (by rw [Bound154.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound153.split) (w:=Bound153.rule) (B:=89) (T:=14291) (F:=Bound153.frame)
        (Or.inl rfl) Bound153.entered Bound153.prefix_agrees
        Bound153.bounded (by decide) (by rw [Bound153.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound152.split) (w:=Bound152.rule) (B:=93) (T:=12199) (F:=Bound152.frame)
        (Or.inr rfl) Bound152.entered Bound152.prefix_agrees
        Bound152.bounded (by decide) (by rw [Bound152.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound151.split) (w:=Bound151.rule) (B:=96) (T:=19171) (F:=Bound151.frame)
        (Or.inl rfl) Bound151.entered Bound151.prefix_agrees
        Bound151.bounded (by decide) (by rw [Bound151.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound150.split) (w:=Bound150.rule) (B:=97) (T:=17795) (F:=Bound150.frame)
        (Or.inl rfl) Bound150.entered Bound150.prefix_agrees
        Bound150.bounded (by decide) (by rw [Bound150.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound149.split) (w:=Bound149.rule) (B:=124) (T:=26065) (F:=Bound149.frame)
        (Or.inl rfl) Bound149.entered Bound149.prefix_agrees
        Bound149.bounded (by decide) (by rw [Bound149.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound148.split) (w:=Bound148.rule) (B:=101) (T:=18093) (F:=Bound148.frame)
        (Or.inl rfl) Bound148.entered Bound148.prefix_agrees
        Bound148.bounded (by decide) (by rw [Bound148.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound147.split) (w:=Bound147.rule) (B:=162) (T:=40522) (F:=Bound147.frame)
        (Or.inl rfl) Bound147.entered Bound147.prefix_agrees
        Bound147.bounded (by decide) (by rw [Bound147.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound146.split) (w:=Bound146.rule) (B:=101) (T:=26781) (F:=Bound146.frame)
        (Or.inl rfl) Bound146.entered Bound146.prefix_agrees
        Bound146.bounded (by decide) (by rw [Bound146.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound145.split) (w:=Bound145.rule) (B:=99) (T:=15564) (F:=Bound145.frame)
        (Or.inr rfl) Bound145.entered Bound145.prefix_agrees
        Bound145.bounded (by decide) (by rw [Bound145.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound144.split) (w:=Bound144.rule) (B:=86) (T:=14483) (F:=Bound144.frame)
        (Or.inl rfl) Bound144.entered Bound144.prefix_agrees
        Bound144.bounded (by decide) (by rw [Bound144.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound143.split) (w:=Bound143.rule) (B:=113) (T:=17971) (F:=Bound143.frame)
        (Or.inr rfl) Bound143.entered Bound143.prefix_agrees
        Bound143.bounded (by decide) (by rw [Bound143.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound142.split) (w:=Bound142.rule) (B:=119) (T:=29082) (F:=Bound142.frame)
        (Or.inl rfl) Bound142.entered Bound142.prefix_agrees
        Bound142.bounded (by decide) (by rw [Bound142.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound141.split) (w:=Bound141.rule) (B:=115) (T:=30603) (F:=Bound141.frame)
        (Or.inl rfl) Bound141.entered Bound141.prefix_agrees
        Bound141.bounded (by decide) (by rw [Bound141.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound140.split) (w:=Bound140.rule) (B:=129) (T:=42255) (F:=Bound140.frame)
        (Or.inl rfl) Bound140.entered Bound140.prefix_agrees
        Bound140.bounded (by decide) (by rw [Bound140.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound139.split) (w:=Bound139.rule) (B:=143) (T:=37325) (F:=Bound139.frame)
        (Or.inl rfl) Bound139.entered Bound139.prefix_agrees
        Bound139.bounded (by decide) (by rw [Bound139.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound138.split) (w:=Bound138.rule) (B:=121) (T:=39040) (F:=Bound138.frame)
        (Or.inl rfl) Bound138.entered Bound138.prefix_agrees
        Bound138.bounded (by decide) (by rw [Bound138.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound137.split) (w:=Bound137.rule) (B:=109) (T:=17381) (F:=Bound137.frame)
        (Or.inl rfl) Bound137.entered Bound137.prefix_agrees
        Bound137.bounded (by decide) (by rw [Bound137.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound136.split) (w:=Bound136.rule) (B:=109) (T:=12587) (F:=Bound136.frame)
        (Or.inl rfl) Bound136.entered Bound136.prefix_agrees
        Bound136.bounded (by decide) (by rw [Bound136.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound135.split) (w:=Bound135.rule) (B:=80) (T:=10807) (F:=Bound135.frame)
        (Or.inl rfl) Bound135.entered Bound135.prefix_agrees
        Bound135.bounded (by decide) (by rw [Bound135.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound134.split) (w:=Bound134.rule) (B:=96) (T:=23655) (F:=Bound134.frame)
        (Or.inl rfl) Bound134.entered Bound134.prefix_agrees
        Bound134.bounded (by decide) (by rw [Bound134.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound133.split) (w:=Bound133.rule) (B:=115) (T:=20920) (F:=Bound133.frame)
        (Or.inr rfl) Bound133.entered Bound133.prefix_agrees
        Bound133.bounded (by decide) (by rw [Bound133.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound132.split) (w:=Bound132.rule) (B:=114) (T:=35321) (F:=Bound132.frame)
        (Or.inr rfl) Bound132.entered Bound132.prefix_agrees
        Bound132.bounded (by decide) (by rw [Bound132.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound131.split) (w:=Bound131.rule) (B:=107) (T:=27683) (F:=Bound131.frame)
        (Or.inl rfl) Bound131.entered Bound131.prefix_agrees
        Bound131.bounded (by decide) (by rw [Bound131.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound130.split) (w:=Bound130.rule) (B:=101) (T:=14141) (F:=Bound130.frame)
        (Or.inl rfl) Bound130.entered Bound130.prefix_agrees
        Bound130.bounded (by decide) (by rw [Bound130.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound129.split) (w:=Bound129.rule) (B:=135) (T:=55434) (F:=Bound129.frame)
        (Or.inl rfl) Bound129.entered Bound129.prefix_agrees
        Bound129.bounded (by decide) (by rw [Bound129.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound128.split) (w:=Bound128.rule) (B:=143) (T:=37656) (F:=Bound128.frame)
        (Or.inl rfl) Bound128.entered Bound128.prefix_agrees
        Bound128.bounded (by decide) (by rw [Bound128.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound127.split) (w:=Bound127.rule) (B:=92) (T:=24637) (F:=Bound127.frame)
        (Or.inl rfl) Bound127.entered Bound127.prefix_agrees
        Bound127.bounded (by decide) (by rw [Bound127.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound126.split) (w:=Bound126.rule) (B:=95) (T:=23643) (F:=Bound126.frame)
        (Or.inl rfl) Bound126.entered Bound126.prefix_agrees
        Bound126.bounded (by decide) (by rw [Bound126.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound125.split) (w:=Bound125.rule) (B:=119) (T:=30219) (F:=Bound125.frame)
        (Or.inr rfl) Bound125.entered Bound125.prefix_agrees
        Bound125.bounded (by decide) (by rw [Bound125.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound124.split) (w:=Bound124.rule) (B:=100) (T:=25595) (F:=Bound124.frame)
        (Or.inr rfl) Bound124.entered Bound124.prefix_agrees
        Bound124.bounded (by decide) (by rw [Bound124.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound123.split) (w:=Bound123.rule) (B:=93) (T:=30246) (F:=Bound123.frame)
        (Or.inl rfl) Bound123.entered Bound123.prefix_agrees
        Bound123.bounded (by decide) (by rw [Bound123.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound122.split) (w:=Bound122.rule) (B:=142) (T:=40541) (F:=Bound122.frame)
        (Or.inr rfl) Bound122.entered Bound122.prefix_agrees
        Bound122.bounded (by decide) (by rw [Bound122.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound121.split) (w:=Bound121.rule) (B:=107) (T:=19565) (F:=Bound121.frame)
        (Or.inr rfl) Bound121.entered Bound121.prefix_agrees
        Bound121.bounded (by decide) (by rw [Bound121.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound120.split) (w:=Bound120.rule) (B:=160) (T:=38437) (F:=Bound120.frame)
        (Or.inl rfl) Bound120.entered Bound120.prefix_agrees
        Bound120.bounded (by decide) (by rw [Bound120.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound119.split) (w:=Bound119.rule) (B:=138) (T:=36586) (F:=Bound119.frame)
        (Or.inl rfl) Bound119.entered Bound119.prefix_agrees
        Bound119.bounded (by decide) (by rw [Bound119.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound118.split) (w:=Bound118.rule) (B:=120) (T:=20870) (F:=Bound118.frame)
        (Or.inr rfl) Bound118.entered Bound118.prefix_agrees
        Bound118.bounded (by decide) (by rw [Bound118.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound117.split) (w:=Bound117.rule) (B:=119) (T:=41626) (F:=Bound117.frame)
        (Or.inr rfl) Bound117.entered Bound117.prefix_agrees
        Bound117.bounded (by decide) (by rw [Bound117.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound116.split) (w:=Bound116.rule) (B:=84) (T:=19403) (F:=Bound116.frame)
        (Or.inr rfl) Bound116.entered Bound116.prefix_agrees
        Bound116.bounded (by decide) (by rw [Bound116.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound115.split) (w:=Bound115.rule) (B:=100) (T:=14454) (F:=Bound115.frame)
        (Or.inl rfl) Bound115.entered Bound115.prefix_agrees
        Bound115.bounded (by decide) (by rw [Bound115.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound114.split) (w:=Bound114.rule) (B:=141) (T:=40347) (F:=Bound114.frame)
        (Or.inl rfl) Bound114.entered Bound114.prefix_agrees
        Bound114.bounded (by decide) (by rw [Bound114.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound113.split) (w:=Bound113.rule) (B:=125) (T:=33511) (F:=Bound113.frame)
        (Or.inl rfl) Bound113.entered Bound113.prefix_agrees
        Bound113.bounded (by decide) (by rw [Bound113.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound112.split) (w:=Bound112.rule) (B:=104) (T:=12661) (F:=Bound112.frame)
        (Or.inl rfl) Bound112.entered Bound112.prefix_agrees
        Bound112.bounded (by decide) (by rw [Bound112.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound111.split) (w:=Bound111.rule) (B:=162) (T:=58509) (F:=Bound111.frame)
        (Or.inl rfl) Bound111.entered Bound111.prefix_agrees
        Bound111.bounded (by decide) (by rw [Bound111.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound110.split) (w:=Bound110.rule) (B:=135) (T:=27773) (F:=Bound110.frame)
        (Or.inl rfl) Bound110.entered Bound110.prefix_agrees
        Bound110.bounded (by decide) (by rw [Bound110.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound109.split) (w:=Bound109.rule) (B:=123) (T:=24572) (F:=Bound109.frame)
        (Or.inl rfl) Bound109.entered Bound109.prefix_agrees
        Bound109.bounded (by decide) (by rw [Bound109.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound108.split) (w:=Bound108.rule) (B:=121) (T:=27264) (F:=Bound108.frame)
        (Or.inr rfl) Bound108.entered Bound108.prefix_agrees
        Bound108.bounded (by decide) (by rw [Bound108.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound107.split) (w:=Bound107.rule) (B:=132) (T:=28553) (F:=Bound107.frame)
        (Or.inr rfl) Bound107.entered Bound107.prefix_agrees
        Bound107.bounded (by decide) (by rw [Bound107.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound106.split) (w:=Bound106.rule) (B:=124) (T:=41704) (F:=Bound106.frame)
        (Or.inl rfl) Bound106.entered Bound106.prefix_agrees
        Bound106.bounded (by decide) (by rw [Bound106.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound105.split) (w:=Bound105.rule) (B:=121) (T:=31779) (F:=Bound105.frame)
        (Or.inl rfl) Bound105.entered Bound105.prefix_agrees
        Bound105.bounded (by decide) (by rw [Bound105.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound104.split) (w:=Bound104.rule) (B:=128) (T:=21551) (F:=Bound104.frame)
        (Or.inl rfl) Bound104.entered Bound104.prefix_agrees
        Bound104.bounded (by decide) (by rw [Bound104.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound103.split) (w:=Bound103.rule) (B:=159) (T:=37341) (F:=Bound103.frame)
        (Or.inr rfl) Bound103.entered Bound103.prefix_agrees
        Bound103.bounded (by decide) (by rw [Bound103.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound102.split) (w:=Bound102.rule) (B:=164) (T:=47499) (F:=Bound102.frame)
        (Or.inr rfl) Bound102.entered Bound102.prefix_agrees
        Bound102.bounded (by decide) (by rw [Bound102.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound101.split) (w:=Bound101.rule) (B:=149) (T:=27137) (F:=Bound101.frame)
        (Or.inr rfl) Bound101.entered Bound101.prefix_agrees
        Bound101.bounded (by decide) (by rw [Bound101.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound100.split) (w:=Bound100.rule) (B:=114) (T:=21171) (F:=Bound100.frame)
        (Or.inl rfl) Bound100.entered Bound100.prefix_agrees
        Bound100.bounded (by decide) (by rw [Bound100.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound99.split) (w:=Bound99.rule) (B:=91) (T:=20511) (F:=Bound99.frame)
        (Or.inl rfl) Bound99.entered Bound99.prefix_agrees
        Bound99.bounded (by decide) (by rw [Bound99.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound98.split) (w:=Bound98.rule) (B:=114) (T:=15846) (F:=Bound98.frame)
        (Or.inl rfl) Bound98.entered Bound98.prefix_agrees
        Bound98.bounded (by decide) (by rw [Bound98.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound97.split) (w:=Bound97.rule) (B:=111) (T:=31345) (F:=Bound97.frame)
        (Or.inr rfl) Bound97.entered Bound97.prefix_agrees
        Bound97.bounded (by decide) (by rw [Bound97.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound96.split) (w:=Bound96.rule) (B:=119) (T:=40837) (F:=Bound96.frame)
        (Or.inl rfl) Bound96.entered Bound96.prefix_agrees
        Bound96.bounded (by decide) (by rw [Bound96.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound95.split) (w:=Bound95.rule) (B:=164) (T:=68898) (F:=Bound95.frame)
        (Or.inl rfl) Bound95.entered Bound95.prefix_agrees
        Bound95.bounded (by decide) (by rw [Bound95.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound94.split) (w:=Bound94.rule) (B:=127) (T:=40627) (F:=Bound94.frame)
        (Or.inl rfl) Bound94.entered Bound94.prefix_agrees
        Bound94.bounded (by decide) (by rw [Bound94.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound93.split) (w:=Bound93.rule) (B:=119) (T:=43802) (F:=Bound93.frame)
        (Or.inr rfl) Bound93.entered Bound93.prefix_agrees
        Bound93.bounded (by decide) (by rw [Bound93.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound92.split) (w:=Bound92.rule) (B:=104) (T:=24795) (F:=Bound92.frame)
        (Or.inr rfl) Bound92.entered Bound92.prefix_agrees
        Bound92.bounded (by decide) (by rw [Bound92.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound91.split) (w:=Bound91.rule) (B:=133) (T:=39974) (F:=Bound91.frame)
        (Or.inr rfl) Bound91.entered Bound91.prefix_agrees
        Bound91.bounded (by decide) (by rw [Bound91.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound90.split) (w:=Bound90.rule) (B:=111) (T:=38338) (F:=Bound90.frame)
        (Or.inr rfl) Bound90.entered Bound90.prefix_agrees
        Bound90.bounded (by decide) (by rw [Bound90.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound89.split) (w:=Bound89.rule) (B:=118) (T:=20599) (F:=Bound89.frame)
        (Or.inr rfl) Bound89.entered Bound89.prefix_agrees
        Bound89.bounded (by decide) (by rw [Bound89.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound88.split) (w:=Bound88.rule) (B:=113) (T:=19874) (F:=Bound88.frame)
        (Or.inl rfl) Bound88.entered Bound88.prefix_agrees
        Bound88.bounded (by decide) (by rw [Bound88.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound87.split) (w:=Bound87.rule) (B:=120) (T:=23571) (F:=Bound87.frame)
        (Or.inl rfl) Bound87.entered Bound87.prefix_agrees
        Bound87.bounded (by decide) (by rw [Bound87.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound86.split) (w:=Bound86.rule) (B:=123) (T:=49608) (F:=Bound86.frame)
        (Or.inl rfl) Bound86.entered Bound86.prefix_agrees
        Bound86.bounded (by decide) (by rw [Bound86.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound85.split) (w:=Bound85.rule) (B:=154) (T:=23435) (F:=Bound85.frame)
        (Or.inr rfl) Bound85.entered Bound85.prefix_agrees
        Bound85.bounded (by decide) (by rw [Bound85.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound84.split) (w:=Bound84.rule) (B:=150) (T:=31089) (F:=Bound84.frame)
        (Or.inl rfl) Bound84.entered Bound84.prefix_agrees
        Bound84.bounded (by decide) (by rw [Bound84.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound83.split) (w:=Bound83.rule) (B:=142) (T:=23461) (F:=Bound83.frame)
        (Or.inr rfl) Bound83.entered Bound83.prefix_agrees
        Bound83.bounded (by decide) (by rw [Bound83.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound82.split) (w:=Bound82.rule) (B:=137) (T:=19263) (F:=Bound82.frame)
        (Or.inl rfl) Bound82.entered Bound82.prefix_agrees
        Bound82.bounded (by decide) (by rw [Bound82.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound81.split) (w:=Bound81.rule) (B:=98) (T:=11079) (F:=Bound81.frame)
        (Or.inl rfl) Bound81.entered Bound81.prefix_agrees
        Bound81.bounded (by decide) (by rw [Bound81.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound80.split) (w:=Bound80.rule) (B:=123) (T:=27255) (F:=Bound80.frame)
        (Or.inr rfl) Bound80.entered Bound80.prefix_agrees
        Bound80.bounded (by decide) (by rw [Bound80.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound79.split) (w:=Bound79.rule) (B:=106) (T:=31120) (F:=Bound79.frame)
        (Or.inr rfl) Bound79.entered Bound79.prefix_agrees
        Bound79.bounded (by decide) (by rw [Bound79.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound78.split) (w:=Bound78.rule) (B:=133) (T:=43090) (F:=Bound78.frame)
        (Or.inr rfl) Bound78.entered Bound78.prefix_agrees
        Bound78.bounded (by decide) (by rw [Bound78.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound77.split) (w:=Bound77.rule) (B:=168) (T:=64199) (F:=Bound77.frame)
        (Or.inl rfl) Bound77.entered Bound77.prefix_agrees
        Bound77.bounded (by decide) (by rw [Bound77.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound76.split) (w:=Bound76.rule) (B:=120) (T:=13905) (F:=Bound76.frame)
        (Or.inl rfl) Bound76.entered Bound76.prefix_agrees
        Bound76.bounded (by decide) (by rw [Bound76.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound75.split) (w:=Bound75.rule) (B:=174) (T:=50402) (F:=Bound75.frame)
        (Or.inl rfl) Bound75.entered Bound75.prefix_agrees
        Bound75.bounded (by decide) (by rw [Bound75.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound74.split) (w:=Bound74.rule) (B:=128) (T:=41547) (F:=Bound74.frame)
        (Or.inr rfl) Bound74.entered Bound74.prefix_agrees
        Bound74.bounded (by decide) (by rw [Bound74.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound73.split) (w:=Bound73.rule) (B:=114) (T:=15883) (F:=Bound73.frame)
        (Or.inl rfl) Bound73.entered Bound73.prefix_agrees
        Bound73.bounded (by decide) (by rw [Bound73.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound72.split) (w:=Bound72.rule) (B:=90) (T:=12139) (F:=Bound72.frame)
        (Or.inl rfl) Bound72.entered Bound72.prefix_agrees
        Bound72.bounded (by decide) (by rw [Bound72.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound71.split) (w:=Bound71.rule) (B:=91) (T:=21602) (F:=Bound71.frame)
        (Or.inl rfl) Bound71.entered Bound71.prefix_agrees
        Bound71.bounded (by decide) (by rw [Bound71.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound70.split) (w:=Bound70.rule) (B:=121) (T:=29458) (F:=Bound70.frame)
        (Or.inr rfl) Bound70.entered Bound70.prefix_agrees
        Bound70.bounded (by decide) (by rw [Bound70.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound69.split) (w:=Bound69.rule) (B:=116) (T:=19607) (F:=Bound69.frame)
        (Or.inl rfl) Bound69.entered Bound69.prefix_agrees
        Bound69.bounded (by decide) (by rw [Bound69.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound68.split) (w:=Bound68.rule) (B:=143) (T:=31025) (F:=Bound68.frame)
        (Or.inl rfl) Bound68.entered Bound68.prefix_agrees
        Bound68.bounded (by decide) (by rw [Bound68.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound67.split) (w:=Bound67.rule) (B:=143) (T:=31395) (F:=Bound67.frame)
        (Or.inl rfl) Bound67.entered Bound67.prefix_agrees
        Bound67.bounded (by decide) (by rw [Bound67.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound66.split) (w:=Bound66.rule) (B:=169) (T:=47925) (F:=Bound66.frame)
        (Or.inr rfl) Bound66.entered Bound66.prefix_agrees
        Bound66.bounded (by decide) (by rw [Bound66.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound65.split) (w:=Bound65.rule) (B:=117) (T:=32309) (F:=Bound65.frame)
        (Or.inl rfl) Bound65.entered Bound65.prefix_agrees
        Bound65.bounded (by decide) (by rw [Bound65.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound64.split) (w:=Bound64.rule) (B:=103) (T:=18072) (F:=Bound64.frame)
        (Or.inl rfl) Bound64.entered Bound64.prefix_agrees
        Bound64.bounded (by decide) (by rw [Bound64.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound63.split) (w:=Bound63.rule) (B:=94) (T:=11115) (F:=Bound63.frame)
        (Or.inl rfl) Bound63.entered Bound63.prefix_agrees
        Bound63.bounded (by decide) (by rw [Bound63.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound62.split) (w:=Bound62.rule) (B:=103) (T:=28383) (F:=Bound62.frame)
        (Or.inr rfl) Bound62.entered Bound62.prefix_agrees
        Bound62.bounded (by decide) (by rw [Bound62.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound61.split) (w:=Bound61.rule) (B:=106) (T:=25340) (F:=Bound61.frame)
        (Or.inr rfl) Bound61.entered Bound61.prefix_agrees
        Bound61.bounded (by decide) (by rw [Bound61.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound60.split) (w:=Bound60.rule) (B:=131) (T:=37820) (F:=Bound60.frame)
        (Or.inr rfl) Bound60.entered Bound60.prefix_agrees
        Bound60.bounded (by decide) (by rw [Bound60.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound59.split) (w:=Bound59.rule) (B:=129) (T:=28204) (F:=Bound59.frame)
        (Or.inr rfl) Bound59.entered Bound59.prefix_agrees
        Bound59.bounded (by decide) (by rw [Bound59.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound58.split) (w:=Bound58.rule) (B:=127) (T:=39847) (F:=Bound58.frame)
        (Or.inl rfl) Bound58.entered Bound58.prefix_agrees
        Bound58.bounded (by decide) (by rw [Bound58.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound57.split) (w:=Bound57.rule) (B:=129) (T:=81325) (F:=Bound57.frame)
        (Or.inr rfl) Bound57.entered Bound57.prefix_agrees
        Bound57.bounded (by decide) (by rw [Bound57.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound56.split) (w:=Bound56.rule) (B:=94) (T:=16927) (F:=Bound56.frame)
        (Or.inr rfl) Bound56.entered Bound56.prefix_agrees
        Bound56.bounded (by decide) (by rw [Bound56.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound55.split) (w:=Bound55.rule) (B:=127) (T:=18599) (F:=Bound55.frame)
        (Or.inl rfl) Bound55.entered Bound55.prefix_agrees
        Bound55.bounded (by decide) (by rw [Bound55.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound54.split) (w:=Bound54.rule) (B:=118) (T:=37262) (F:=Bound54.frame)
        (Or.inl rfl) Bound54.entered Bound54.prefix_agrees
        Bound54.bounded (by decide) (by rw [Bound54.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound53.split) (w:=Bound53.rule) (B:=104) (T:=28455) (F:=Bound53.frame)
        (Or.inr rfl) Bound53.entered Bound53.prefix_agrees
        Bound53.bounded (by decide) (by rw [Bound53.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound52.split) (w:=Bound52.rule) (B:=110) (T:=16372) (F:=Bound52.frame)
        (Or.inl rfl) Bound52.entered Bound52.prefix_agrees
        Bound52.bounded (by decide) (by rw [Bound52.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound51.split) (w:=Bound51.rule) (B:=118) (T:=35798) (F:=Bound51.frame)
        (Or.inr rfl) Bound51.entered Bound51.prefix_agrees
        Bound51.bounded (by decide) (by rw [Bound51.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound50.split) (w:=Bound50.rule) (B:=163) (T:=40768) (F:=Bound50.frame)
        (Or.inr rfl) Bound50.entered Bound50.prefix_agrees
        Bound50.bounded (by decide) (by rw [Bound50.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound49.split) (w:=Bound49.rule) (B:=125) (T:=33218) (F:=Bound49.frame)
        (Or.inr rfl) Bound49.entered Bound49.prefix_agrees
        Bound49.bounded (by decide) (by rw [Bound49.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound48.split) (w:=Bound48.rule) (B:=115) (T:=37185) (F:=Bound48.frame)
        (Or.inl rfl) Bound48.entered Bound48.prefix_agrees
        Bound48.bounded (by decide) (by rw [Bound48.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound47.split) (w:=Bound47.rule) (B:=139) (T:=31631) (F:=Bound47.frame)
        (Or.inr rfl) Bound47.entered Bound47.prefix_agrees
        Bound47.bounded (by decide) (by rw [Bound47.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound46.split) (w:=Bound46.rule) (B:=129) (T:=19184) (F:=Bound46.frame)
        (Or.inl rfl) Bound46.entered Bound46.prefix_agrees
        Bound46.bounded (by decide) (by rw [Bound46.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound45.split) (w:=Bound45.rule) (B:=127) (T:=17337) (F:=Bound45.frame)
        (Or.inr rfl) Bound45.entered Bound45.prefix_agrees
        Bound45.bounded (by decide) (by rw [Bound45.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound44.split) (w:=Bound44.rule) (B:=107) (T:=19787) (F:=Bound44.frame)
        (Or.inr rfl) Bound44.entered Bound44.prefix_agrees
        Bound44.bounded (by decide) (by rw [Bound44.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound43.split) (w:=Bound43.rule) (B:=108) (T:=27838) (F:=Bound43.frame)
        (Or.inr rfl) Bound43.entered Bound43.prefix_agrees
        Bound43.bounded (by decide) (by rw [Bound43.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound42.split) (w:=Bound42.rule) (B:=127) (T:=33018) (F:=Bound42.frame)
        (Or.inr rfl) Bound42.entered Bound42.prefix_agrees
        Bound42.bounded (by decide) (by rw [Bound42.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound41.split) (w:=Bound41.rule) (B:=145) (T:=40293) (F:=Bound41.frame)
        (Or.inr rfl) Bound41.entered Bound41.prefix_agrees
        Bound41.bounded (by decide) (by rw [Bound41.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound40.split) (w:=Bound40.rule) (B:=144) (T:=46962) (F:=Bound40.frame)
        (Or.inr rfl) Bound40.entered Bound40.prefix_agrees
        Bound40.bounded (by decide) (by rw [Bound40.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound39.split) (w:=Bound39.rule) (B:=113) (T:=30591) (F:=Bound39.frame)
        (Or.inr rfl) Bound39.entered Bound39.prefix_agrees
        Bound39.bounded (by decide) (by rw [Bound39.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound38.split) (w:=Bound38.rule) (B:=90) (T:=15023) (F:=Bound38.frame)
        (Or.inr rfl) Bound38.entered Bound38.prefix_agrees
        Bound38.bounded (by decide) (by rw [Bound38.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound37.split) (w:=Bound37.rule) (B:=116) (T:=22572) (F:=Bound37.frame)
        (Or.inl rfl) Bound37.entered Bound37.prefix_agrees
        Bound37.bounded (by decide) (by rw [Bound37.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound36.split) (w:=Bound36.rule) (B:=103) (T:=23267) (F:=Bound36.frame)
        (Or.inr rfl) Bound36.entered Bound36.prefix_agrees
        Bound36.bounded (by decide) (by rw [Bound36.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound35.split) (w:=Bound35.rule) (B:=130) (T:=33060) (F:=Bound35.frame)
        (Or.inr rfl) Bound35.entered Bound35.prefix_agrees
        Bound35.bounded (by decide) (by rw [Bound35.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound34.split) (w:=Bound34.rule) (B:=105) (T:=21747) (F:=Bound34.frame)
        (Or.inr rfl) Bound34.entered Bound34.prefix_agrees
        Bound34.bounded (by decide) (by rw [Bound34.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound33.split) (w:=Bound33.rule) (B:=120) (T:=25229) (F:=Bound33.frame)
        (Or.inr rfl) Bound33.entered Bound33.prefix_agrees
        Bound33.bounded (by decide) (by rw [Bound33.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound32.split) (w:=Bound32.rule) (B:=125) (T:=36157) (F:=Bound32.frame)
        (Or.inr rfl) Bound32.entered Bound32.prefix_agrees
        Bound32.bounded (by decide) (by rw [Bound32.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound31.split) (w:=Bound31.rule) (B:=128) (T:=20687) (F:=Bound31.frame)
        (Or.inr rfl) Bound31.entered Bound31.prefix_agrees
        Bound31.bounded (by decide) (by rw [Bound31.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound30.split) (w:=Bound30.rule) (B:=107) (T:=39463) (F:=Bound30.frame)
        (Or.inr rfl) Bound30.entered Bound30.prefix_agrees
        Bound30.bounded (by decide) (by rw [Bound30.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound29.split) (w:=Bound29.rule) (B:=89) (T:=24675) (F:=Bound29.frame)
        (Or.inr rfl) Bound29.entered Bound29.prefix_agrees
        Bound29.bounded (by decide) (by rw [Bound29.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound28.split) (w:=Bound28.rule) (B:=114) (T:=17800) (F:=Bound28.frame)
        (Or.inl rfl) Bound28.entered Bound28.prefix_agrees
        Bound28.bounded (by decide) (by rw [Bound28.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound27.split) (w:=Bound27.rule) (B:=108) (T:=19922) (F:=Bound27.frame)
        (Or.inr rfl) Bound27.entered Bound27.prefix_agrees
        Bound27.bounded (by decide) (by rw [Bound27.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound26.split) (w:=Bound26.rule) (B:=99) (T:=39276) (F:=Bound26.frame)
        (Or.inl rfl) Bound26.entered Bound26.prefix_agrees
        Bound26.bounded (by decide) (by rw [Bound26.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound25.split) (w:=Bound25.rule) (B:=127) (T:=27426) (F:=Bound25.frame)
        (Or.inr rfl) Bound25.entered Bound25.prefix_agrees
        Bound25.bounded (by decide) (by rw [Bound25.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound24.split) (w:=Bound24.rule) (B:=117) (T:=33353) (F:=Bound24.frame)
        (Or.inr rfl) Bound24.entered Bound24.prefix_agrees
        Bound24.bounded (by decide) (by rw [Bound24.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound23.split) (w:=Bound23.rule) (B:=118) (T:=17079) (F:=Bound23.frame)
        (Or.inl rfl) Bound23.entered Bound23.prefix_agrees
        Bound23.bounded (by decide) (by rw [Bound23.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound22.split) (w:=Bound22.rule) (B:=126) (T:=27379) (F:=Bound22.frame)
        (Or.inr rfl) Bound22.entered Bound22.prefix_agrees
        Bound22.bounded (by decide) (by rw [Bound22.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound21.split) (w:=Bound21.rule) (B:=139) (T:=43901) (F:=Bound21.frame)
        (Or.inl rfl) Bound21.entered Bound21.prefix_agrees
        Bound21.bounded (by decide) (by rw [Bound21.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound20.split) (w:=Bound20.rule) (B:=103) (T:=19523) (F:=Bound20.frame)
        (Or.inr rfl) Bound20.entered Bound20.prefix_agrees
        Bound20.bounded (by decide) (by rw [Bound20.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound19.split) (w:=Bound19.rule) (B:=109) (T:=23432) (F:=Bound19.frame)
        (Or.inl rfl) Bound19.entered Bound19.prefix_agrees
        Bound19.bounded (by decide) (by rw [Bound19.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound18.split) (w:=Bound18.rule) (B:=120) (T:=15171) (F:=Bound18.frame)
        (Or.inl rfl) Bound18.entered Bound18.prefix_agrees
        Bound18.bounded (by decide) (by rw [Bound18.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound17.split) (w:=Bound17.rule) (B:=143) (T:=19987) (F:=Bound17.frame)
        (Or.inr rfl) Bound17.entered Bound17.prefix_agrees
        Bound17.bounded (by decide) (by rw [Bound17.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound16.split) (w:=Bound16.rule) (B:=99) (T:=22290) (F:=Bound16.frame)
        (Or.inr rfl) Bound16.entered Bound16.prefix_agrees
        Bound16.bounded (by decide) (by rw [Bound16.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound15.split) (w:=Bound15.rule) (B:=131) (T:=42471) (F:=Bound15.frame)
        (Or.inr rfl) Bound15.entered Bound15.prefix_agrees
        Bound15.bounded (by decide) (by rw [Bound15.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound14.split) (w:=Bound14.rule) (B:=138) (T:=33153) (F:=Bound14.frame)
        (Or.inr rfl) Bound14.entered Bound14.prefix_agrees
        Bound14.bounded (by decide) (by rw [Bound14.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound13.split) (w:=Bound13.rule) (B:=103) (T:=33579) (F:=Bound13.frame)
        (Or.inl rfl) Bound13.entered Bound13.prefix_agrees
        Bound13.bounded (by decide) (by rw [Bound13.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound12.split) (w:=Bound12.rule) (B:=132) (T:=58108) (F:=Bound12.frame)
        (Or.inr rfl) Bound12.entered Bound12.prefix_agrees
        Bound12.bounded (by decide) (by rw [Bound12.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound11.split) (w:=Bound11.rule) (B:=92) (T:=12801) (F:=Bound11.frame)
        (Or.inl rfl) Bound11.entered Bound11.prefix_agrees
        Bound11.bounded (by decide) (by rw [Bound11.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound10.split) (w:=Bound10.rule) (B:=99) (T:=13650) (F:=Bound10.frame)
        (Or.inr rfl) Bound10.entered Bound10.prefix_agrees
        Bound10.bounded (by decide) (by rw [Bound10.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound09.split) (w:=Bound09.rule) (B:=87) (T:=11759) (F:=Bound09.frame)
        (Or.inl rfl) Bound09.entered Bound09.prefix_agrees
        Bound09.bounded (by decide) (by rw [Bound09.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound08.split) (w:=Bound08.rule) (B:=129) (T:=28846) (F:=Bound08.frame)
        (Or.inr rfl) Bound08.entered Bound08.prefix_agrees
        Bound08.bounded (by decide) (by rw [Bound08.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound07.split) (w:=Bound07.rule) (B:=95) (T:=27569) (F:=Bound07.frame)
        (Or.inr rfl) Bound07.entered Bound07.prefix_agrees
        Bound07.bounded (by decide) (by rw [Bound07.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound06.split) (w:=Bound06.rule) (B:=113) (T:=31419) (F:=Bound06.frame)
        (Or.inl rfl) Bound06.entered Bound06.prefix_agrees
        Bound06.bounded (by decide) (by rw [Bound06.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound05.split) (w:=Bound05.rule) (B:=132) (T:=30473) (F:=Bound05.frame)
        (Or.inr rfl) Bound05.entered Bound05.prefix_agrees
        Bound05.bounded (by decide) (by rw [Bound05.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound04.split) (w:=Bound04.rule) (B:=134) (T:=37782) (F:=Bound04.frame)
        (Or.inl rfl) Bound04.entered Bound04.prefix_agrees
        Bound04.bounded (by decide) (by rw [Bound04.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound03.split) (w:=Bound03.rule) (B:=121) (T:=36967) (F:=Bound03.frame)
        (Or.inr rfl) Bound03.entered Bound03.prefix_agrees
        Bound03.bounded (by decide) (by rw [Bound03.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound02.split) (w:=Bound02.rule) (B:=107) (T:=18393) (F:=Bound02.frame)
        (Or.inl rfl) Bound02.entered Bound02.prefix_agrees
        Bound02.bounded (by decide) (by rw [Bound02.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound01.split) (w:=Bound01.rule) (B:=106) (T:=19104) (F:=Bound01.frame)
        (Or.inl rfl) Bound01.entered Bound01.prefix_agrees
        Bound01.bounded (by decide) (by rw [Bound01.rule,Lift.length]; decide) (by decide) k
    · exact useBound (e:=Bound00.split) (w:=Bound00.rule) (B:=108) (T:=29995) (F:=Bound00.frame)
        (Or.inl rfl) Bound00.entered Bound00.prefix_agrees
        Bound00.bounded (by decide) (by rw [Bound00.rule,Lift.length]; decide) (by decide) k

#print axioms any_payload
end Tails10
