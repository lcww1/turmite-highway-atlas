import TurmiteLean.Highways.SingleRight.SecondHighway

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas

variable {m : Nat}

/-- Cyclic cuts of arbitrary lists, including an empty prefix or suffix. -/
def Cut {α : Type} (x y : List α) : Prop :=
  ∃ a b, x = a ++ b ∧ y = b ++ a

def Same (x y : List Bool) : Prop := Cut x y ∨ Cut (x.map (!·)) y

def turns (d : Split m) := block d ++ block d.flip

@[simp] theorem flip_flip (d : Split m) : d.flip.flip = d := by cases d; rfl

theorem encode_append (xs ys : List Nat) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih => simp [encode,ih]

private theorem aligned {xs : List Nat} {a b : List Bool}
    (e : encode xs = a ++ true :: b) :
    ∃ u v, xs = u ++ v ∧ a = encode u ∧ true :: b = encode v := by
  induction xs generalizing a with
  | nil => simp [encode] at e
  | cons x xs ih =>
    cases a with
    | nil => exact ⟨[],x::xs,rfl,rfl,e.symm⟩
    | cons y a =>
      have ⟨hy, h⟩ := List.cons.inj e
      change List.replicate x false ++ encode xs = a ++ true :: b at h
      rcases List.append_eq_append_iff.mp h with ⟨s,ha,hb⟩ | ⟨s,ha,hb⟩
      · obtain ⟨u,v,hu,hs,hv⟩ := ih hb
        exact ⟨x::u,v,by simp [hu],by simp [ha,hs,← hy,encode],hv⟩
      · cases s with
        | nil => obtain ⟨u,v,hu,hs,hv⟩ := ih (a := []) hb.symm
                 exact ⟨x::u,v,by simp [hu],by simp [← hy,encode,← hs,ha],hv⟩
        | cons z s =>
          have hz := (List.cons.inj hb).1
          have bad : true ∈ List.replicate x false := by rw [ha]; simp [← hz]
          simp at bad

theorem gap_cut {xs ys : List Nat} (e : Cut (encode xs) (encode ys)) : Cut xs ys := by
  obtain ⟨a,b,h,g⟩ := e
  cases b with
  | nil =>
    simp at h g
    exact ⟨[],xs,rfl, by simpa using encode_injective (g.trans h.symm)⟩
  | cons t b =>
    have ht : t = true := by
      cases ys with
      | nil => simp [encode] at g
      | cons y ys => exact (List.cons.inj g).1.symm
    subst t
    obtain ⟨u,v,hu,ha,hb⟩ := aligned h
    exact ⟨u,v,hu,encode_injective (by rw [g,encode_append,← ha,← hb])⟩

private theorem mirror_impossible (d e : Split m) : ¬ Cut ((turns d).map (!·)) (turns e) := by
  rintro ⟨a,b,h,g⟩
  have comp (l : List Bool) : (l.map (!·)).count true + l.count true = l.length := by
    induction l with
    | nil => decide
    | cons z l ih => cases z <;> simp <;> omega
  have num (s : Split m) : (turns s).count true = 58 := by
    simp [turns,List.count_append,block_rights]
  have counts := comp (turns d)
  rw [num,h,List.count_append] at counts
  have other := num e
  rw [g,List.count_append] at other
  have len : (turns d).length = 80*(m+2)-68 := (List.length_append).trans (period_eq d)
  have := d.aa
  omega

private theorem marker (d : Split m) (i : Nat) (hi : i < 29) (tail : List Nat)
    (h : ((gaps d).drop i ++ tail).take 4 = [0,0,1,2]) : i = 0 := by
  have hm : 3 ≤ m := by have := d.aa; omega
  cases i with
  | zero => rfl
  | succ i =>
    iterate 28
      cases i
      · simp [gaps] at h <;> omega
      rename_i i
    omega

theorem recover (d e : Split m) (h : Same (turns d) (turns e)) :
    e = d ∨ e = d.flip := by
  have hc := h.resolve_right (mirror_impossible d e)
  unfold turns block at hc
  rw [← encode_append, ← encode_append] at hc
  obtain ⟨a,b,hx,hy⟩ := gap_cut hc
  have start : (b++a).take 4 = [0,0,1,2] := by rw [← hy]; rfl
  have inj (x y : Split m) (eq : gaps x ++ gaps x.flip = gaps y ++ gaps y.flip) : x = y := by
    have q := congrArg (List.take 29) eq
    change gaps x = gaps y at q
    exact block_injective (congrArg encode q)
  by_cases hb : b = []
  · left
    subst b
    apply inj
    simp [hx,hy]
  rcases List.append_eq_append_iff.mp hx with ⟨s,ha,hs⟩ | ⟨s,ha,hs⟩
  · have len : (gaps d.flip).length = 29 := rfl
    rw [hs,List.length_append] at len
    have pos : 0 < b.length := List.length_pos_iff.mpr hb
    rw [ha,← List.append_assoc] at start
    have k := marker d.flip s.length (by omega) (gaps d ++ s) (by rw [hs,List.drop_left]; simpa [List.append_assoc] using start)
    have : s = [] := List.eq_nil_of_length_eq_zero k
    subst s
    right
    apply inj
    rw [flip_flip]
    simp_all
  · by_cases empty : s = []
    · right
      apply inj
      rw [flip_flip]
      simp_all
    have len : (gaps d).length = 29 := rfl
    rw [ha,List.length_append] at len
    have pos : 0 < s.length := List.length_pos_iff.mpr empty
    have k := marker d a.length (by omega) (gaps d.flip ++ a) (by rw [ha,List.drop_left]; simpa [hs,List.append_assoc] using start)
    have : a = [] := List.eq_nil_of_length_eq_zero k
    subst a
    left
    apply inj
    simp [hx,hy]

theorem same_iff (d e : Split m) : Same (turns d) (turns e) ↔ e = d ∨ e = d.flip := by
  refine ⟨recover d e, ?_⟩
  rintro (h|h) <;> subst e
  · exact Or.inl ⟨[],turns d,rfl,(List.append_nil _).symm⟩
  · exact Or.inl ⟨block d,block d.flip,rfl,by unfold turns; rw [flip_flip]⟩

private def pairs (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem len_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change ((ys.map fun y => (x,y)) ++ pairs xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem nodup_pairs {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  rw [pairs,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq)) hy
  · refine List.Pairwise.imp ?_ hx
    intro a b hab x hx' y hy' h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy'
    exact hab (congrArg Prod.fst h)

private theorem mem_pairs {xs : List α} {ys : List β} {x : α} {y : β}
    (a : x ∈ xs) (b : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨y,b,rfl⟩⟩

abbrev Triple (m : Nat) := (Fin (m-2) × Fin (m-1)) × Fin (m+1)

def ofTriple (t : Triple m) : Split m :=
  let ((a,b),c) := t
  ⟨a,b,c,m-3-a,m-2-b,m-c,by omega,by omega,by omega⟩

theorem ofTriple_injective : Function.Injective (ofTriple (m:=m)) := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩ eq
  have ha : a.val = x.val := congrArg Split.a eq
  have hb : b.val = y.val := congrArg Split.b eq
  have hc : c.val = z.val := congrArg Split.c eq
  rw [Fin.ext ha,Fin.ext hb,Fin.ext hc]

def allSplits (m : Nat) : List (Split m) :=
  (pairs (pairs (List.finRange (m-2)) (List.finRange (m-1))) (List.finRange (m+1))).map ofTriple

theorem all_length (m : Nat) : (allSplits m).length = (m-2)*(m-1)*(m+1) := by
  simp [allSplits,len_pairs]

theorem all_nodup (m : Nat) : (allSplits m).Nodup := by
  rw [allSplits,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (ofTriple_injective eq))
    (nodup_pairs (nodup_pairs (List.nodup_finRange _) (List.nodup_finRange _)) (List.nodup_finRange _))

theorem all_mem (d : Split m) : d ∈ allSplits m := by
  rcases d with ⟨a,b,c,A,B,C,h₁,h₂,h₃⟩
  let t : Triple m := ((⟨a,by omega⟩,⟨b,by omega⟩),⟨c,by omega⟩)
  refine List.mem_map.mpr ⟨t,mem_pairs (mem_pairs (List.mem_finRange _) (List.mem_finRange _))
    (List.mem_finRange _),?_⟩
  simp [t,ofTriple]
  omega

def choose (d : Split m) := decide (d.a < d.A ∨ (d.a = d.A ∧ d.b < d.B))
def reps (m : Nat) := (allSplits m).filter choose

theorem choose_flip (d : Split m) : choose d.flip = !choose d := by
  have aa := d.aa
  have bb := d.bb
  by_cases h : d.a < d.A
  · simp [choose,Split.flip,h,show ¬d.A < d.a by omega,show d.A ≠ d.a by omega]
  by_cases i : d.A < d.a
  · simp [choose,Split.flip,i,h,show d.a ≠ d.A by omega]
  have j : d.a = d.A := by omega
  by_cases k : d.b < d.B
  · simp [choose,Split.flip,j,k,show ¬d.B < d.b by omega]
  · simp [choose,Split.flip,j,k,show d.B < d.b by omega]

theorem mem_reps (d : Split m) : d ∈ reps m ↔ choose d = true := by
  simp [reps,all_mem]

private theorem partition (f : α → Bool) (l : List α) :
    (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h,List.filter] <;> omega

theorem count (m : Nat) : (reps m).length = (m-2)*(m-1)*(m+1)/2 := by
  have inj : Function.Injective (Split.flip (m:=m)) := by
    intro x y h
    simpa using congrArg Split.flip h
  have nd : ((allSplits m).map Split.flip).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun h eq => h (inj eq)) (all_nodup m)
  have perm : ((allSplits m).map Split.flip).Perm (allSplits m) := by
    apply (List.perm_ext_iff_of_nodup nd (all_nodup m)).mpr
    exact fun d => ⟨fun _ => all_mem _, fun _ => List.mem_map.mpr ⟨d.flip,all_mem _,flip_flip _⟩⟩
  have eq := (perm.filter choose).length_eq
  rw [List.filter_map,List.length_map] at eq
  have comp : choose (m:=m) ∘ Split.flip = fun d => !choose d := funext choose_flip
  rw [comp] at eq
  have h := partition choose (allSplits m)
  rw [eq,all_length] at h
  unfold reps
  omega

/-- The actual turns of the admitted seeded highway in its first full period. -/
def physical (d : Split m) := trace m (seed d) (80*(m+2)-68)

theorem physical_eq (d : Split m) : physical d = turns d := by
  unfold physical
  rw [← period_eq d]
  exact (double_entry (seed_entry d)).2

theorem traversal_count (n : Nat) (hn : 5 ≤ n) :
    ∃ rs : List (Split (n-2)), rs.Nodup ∧ rs.length = (n-4)*(n-3)*(n-1)/2 ∧
      (∀ d : Split (n-2), ∃ e ∈ rs, Same (physical d) (physical e)) ∧
      (∀ d ∈ rs, ∀ e ∈ rs, Same (physical d) (physical e) → d = e) := by
  refine ⟨reps _,(List.Pairwise.filter _ (all_nodup _)),?_,?_,?_⟩
  · rw [count,show n-2-2 = n-4 by omega,show n-2-1 = n-3 by omega,show n-2+1 = n-1 by omega]
  · intro d
    cases h : choose d with
    | true => exact ⟨d,(mem_reps d).mpr h,by rw [physical_eq,same_iff]; exact .inl rfl⟩
    | false =>
      exact ⟨d.flip,by rw [mem_reps,choose_flip,h]; rfl,
        by rw [physical_eq,physical_eq,same_iff]; exact .inr rfl⟩
  · intro d hd e he h
    rw [physical_eq,physical_eq,same_iff] at h
    rcases h with h|h
    · exact h.symm
    · rw [h,mem_reps,choose_flip,(mem_reps d).mp hd] at he
      contradiction

end TurmiteLean.Highways.SingleRight.Second.Atlas
