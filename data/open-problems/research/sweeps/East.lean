import RecordGaps

/-! A test using only endpoints of arbitrary windows for rules starting LL. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity.East
open Memory

variable {w : Word} {s : State} {k : ℤ} {a b T : ℕ}
abbrev X (w : Word) (s : State) (t : ℕ) := (pos w s t).1
def BeginsLL (w : Word) : Prop := ∀ c ≤ 1, letter w c = .left
def Fresh (w : Word) (s : State) (a : ℕ) (k : ℤ) (m : ℕ) :=
  ∀ z : Cell, z.1 = k → ink w s a z ≤ m

theorem arrival (first : X w s a < k) (last : k ≤ X w s (a+1)) :
    X w s (a+1) = k ∧ dir w s (a+1) = .east := by
  unfold X at *
  rw [next_pos] at last ⊢
  cases h : dir w s (a+1) <;> simp [h,neighbour] at last ⊢ <;> omega

/-- Enter, turn north, return west, then take another vertical step.
On next entering this column every cell has gained at most one. -/
theorem bounce (ll : BeginsLL w) (here : X w s a = k)
    (east : dir w s a = .east) {m : ℕ} (hm : m ≤ 1)
    (fresh : Fresh w s a k m) (before : a ≤ T) (beyond : k < X w s T) :
    ∃ b, a+4 ≤ b ∧ b+2 ≤ T ∧ X w s b = k ∧
      dir w s b = .east ∧ Fresh w s b k (m+1) := by
  have c : old w s a ≤ m := fresh _ here
  have n : dir w s (a+1) = .north := by
    rw [next_dir, ll _ (by omega), east]; rfl
  have site : pos w s (a+1) = ((pos w s a).1,(pos w s a).2+1) := by
    rw [next_pos,n]; rfl
  have x1 : X w s (a+1) = k := by unfold X; rw [site]; exact here
  have ne : pos w s (a+1) ≠ pos w s a := by
    intro eq
    have f := congrArg Prod.snd eq
    rw [site] at f
    dsimp at f
    omega
  have c1 : old w s (a+1) ≤ m := by
    change ink w s (a+1) (pos w s (a+1)) ≤ m
    rw [next_ink]
    simp only [ne,ite_false]
    exact fresh _ x1
  have west : dir w s (a+2) = .west := by
    rw [next_dir, ll _ (by omega), n]; rfl
  have x2 : X w s (a+2) = k-1 := by
    unfold X
    rw [next_pos,west]
    exact congrArg (fun z : ℤ => z-1) x1
  have x3 : X w s (a+3) = k-1 := by
    unfold X
    rw [next_pos,next_dir,west]
    cases letter w (old w s (a+2)) <;> exact x2
  have late : a+3 < T := by
    by_contra bad
    rcases (show T=a ∨ T=a+1 ∨ T=a+2 ∨ T=a+3 by omega) with e|e|e|e <;> rw [e] at beyond <;> omega
  have ex : ∃ j, a+2 ≤ j ∧ k ≤ X w s j := ⟨T,by omega,by omega⟩
  let b := Nat.find ex
  obtain ⟨ba,bk⟩ : a+2 ≤ b ∧ k ≤ X w s b := Nat.find_spec ex
  have earlier (j : ℕ) (lo : a+2 ≤ j) (hi : j < b) : X w s j < k :=
    lt_of_not_ge fun h => Nat.find_min ex hi ⟨lo,h⟩
  have ab : a+4 ≤ b := by
    by_contra bad
    rcases (show b=a+2 ∨ b=a+3 by omega) with e|e <;> rw [e] at bk <;> omega
  have first := earlier (b-1) (by omega) (by omega)
  have reach := arrival first (by rwa [Nat.sub_add_cancel (show 1 ≤ b by omega)])
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at reach
  have l : b ≤ T := Nat.find_min' ex ⟨by omega,by omega⟩
  have xnext : X w s (b+1) = k := by
    unfold X
    rw [next_pos,next_dir,reach.2]
    cases letter w (old w s b) <;> exact reach.1
  have late' : b+2 ≤ T := by
    by_contra bad
    rcases (show T=b ∨ T=b+1 by omega) with e|e <;> rw [e] at beyond <;> omega
  refine ⟨b,ab,late',reach.1,reach.2,fun z hz => ?_⟩
  have off (j : ℕ) (lo : a+2 ≤ j) (hi : j < b) : pos w s j ≠ z := by
    intro eq
    have f := earlier j lo hi
    unfold X at f
    rw [eq,hz] at f
    omega
  rw [untouched (by omega) off, next_ink, next_ink]
  have := fresh z hz
  have := Nat.mod_le (old w s a+1) w.turns.length
  have := Nat.mod_le (old w s (a+1)+1) w.turns.length
  split
  · omega
  split <;> omega

theorem bound (ll : BeginsLL w) (paint : Painted s) :
    ∃ B : ℤ, ∀ t : ℕ, 10 * X w s t - t ≤ B := by
  obtain ⟨B,h0,clear⟩ := clear_start w paint .east
  change X w s 0 < B at h0
  refine ⟨10*B,fun t => ?_⟩
  by_cases far : B ≤ X w s t
  · let N := (X w s t - B).toNat
    have eq : X w s t = B + N := by unfold N; omega
    obtain ⟨f,r⟩ := make_records (x:=height w s .east) (B:=B) (T:=t) (N:=N)
      h0 (fun u => (unit w s .east u).2) (ge_of_eq eq)
    have rate (i : ℕ) (le : i ≤ N) : 10*i ≤ f i := by
      induction i with
      | zero => omega
      | succ i ih =>
        have hi : i ≤ N := by omega
        have ha : X w s (f i) = B+i := r.hit i hi
        have hb : X w s (f (i+1)) = B+((i+1:ℕ):ℤ) := r.hit (i+1) le
        have strict := r.strict (i:=i) (j:=i+1) (by omega) le
        have fresh : Fresh w s (f i) (B+i) 0 :=
          fun z hz => le_of_eq (record_blank clear r hi (ge_of_eq hz))
        have hd : dir w s (f i) = .east := by
          have pos : 0 < f i := by
            by_contra bad
            rw [show f i = 0 by omega] at ha
            omega
          have prev : X w s (f i - 1) < B+i := r.before i hi _ (by omega)
          have res := arrival prev (by rw [Nat.sub_add_cancel pos,ha])
          rw [Nat.sub_add_cancel pos] at res
          exact res.2
        obtain ⟨b,ab,bt,hx,he,hf⟩ := bounce ll ha hd (by decide) fresh
          (T:=f (i+1)) (by omega) (by omega)
        obtain ⟨c,bc,ct,_⟩ := bounce ll hx he (by decide) hf
          (T:=f (i+1)) (by omega) (by omega)
        have := ih hi
        omega
    have := rate N (le_refl _)
    have := r.bound N
    omega
  · omega

def Bursts (w : Word) (s : State) :=
  ∀ C : ℤ, ∃ a b : ℕ, a ≤ b ∧ C < 10*(X w s b - X w s a) - ((b:ℤ)-a)

theorem bursts_force_plateaux (ll : BeginsLL w) (valid : Valid w s) (paint : Painted s)
    (bursts : Bursts w s) : LongPlateaux w s := by
  apply (plateaux_iff valid paint).mpr
  rintro ⟨A,p,v,hp,_,tr⟩
  obtain ⟨B,hB⟩ := bound ll paint
  have lower (t : ℕ) : X w s 0 - t ≤ X w s t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := (unit w s .east t).1
      change X w s t ≤ X w s (t+1) + 1 at h
      omega
  let C := B - 10*X w s 0 + 11*((A:ℤ)+p)
  obtain ⟨a,b,le,bad⟩ := bursts C
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases early : a < A+p
    · have := lower a
      have := hB b
      unfold C at bad
      omega
    have ha := tr (a-p) (by omega)
    have hb := tr (b-p) (by omega)
    rw [Nat.sub_add_cancel (show p ≤ a by omega)] at ha
    rw [Nat.sub_add_cancel (show p ≤ b by omega)] at hb
    apply ih (a-p) (by omega) (b-p) (by omega)
    unfold X at bad ⊢
    rw [ha,hb] at bad
    simp only [shift] at bad
    omega

#print axioms bound
#print axioms bursts_force_plateaux

end TurmiteLean.Highways.Velocity.East
