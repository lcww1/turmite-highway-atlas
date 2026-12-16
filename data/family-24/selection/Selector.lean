import TurmiteLean.Orders

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas

variable {m : Nat} {d e : Split m} {F G : Frame} {s t : State}

abbrev OrderKey := Nat × Nat × Nat

def key (d : Split m) : OrderKey := (d.a,d.b,d.c)
def exchange (m : Nat) (k : OrderKey) : OrderKey := (m-3-k.1,m-2-k.2.1,m-k.2.2)

/-- Read three old colours at a *certified* block start in its own frame. -/
def readKey (m : Nat) (F : Frame) (s : State) : OrderKey :=
  (m-2-s.symbols (F.place (-3,-2)), m-1-s.symbols (F.place (-1,-4)),
   m-s.symbols (F.place (3,-2)))

theorem recovered (h : Entry d F s) : readKey m F s = key d := by
  unfold readKey key
  rw [h.tape (-3,-2) (by decide), h.tape (-1,-4) (by decide), h.tape (3,-2) (by decide)]
  change (m-2-(d.A+1),m-1-(d.B+1),m-d.C) = (d.a,d.b,d.c)
  have := d.aa
  have := d.bb
  have := d.cc
  simp only [Prod.mk.injEq]
  omega

theorem key_injective : Function.Injective (key (m:=m)) := by
  rintro ⟨a,b,c,A,B,C,ha,hb,hc⟩ ⟨x,y,z,X,Y,Z,hx,hy,hz⟩ h
  simp only [key,Prod.mk.injEq] at h
  have a' : a=x := by omega
  have b' : b=y := by omega
  have c' : c=z := by omega
  have A' : A=X := by omega
  have B' : B=Y := by omega
  have C' : C=Z := by omega
  subst x y z X Y Z
  rfl

theorem exchange_key (d : Split m) : exchange m (key d) = key d.flip := by
  have := d.aa
  have := d.bb
  have := d.cc
  simp only [exchange,key,Split.flip,Prod.mk.injEq]
  omega

theorem next_key (h : Entry d F s) :
    readKey m F.next (run m s (time d)) = exchange m (readKey m F s) := by
  rw [recovered (propagate h).1,recovered h,exchange_key]

def cycleOf (m : Nat) (s : State) := trace m s (80*(m+2)-68)

theorem actual_cycle (h : Entry d F s) : cycleOf m s = turns d := by
  unfold cycleOf
  rw [← period_eq d]
  exact (double_entry h).2

/-- This equivalence concerns physical traces, even in different rotated frames. -/
theorem order_of_three (h : Entry d F s) (g : Entry e G t) :
    Same (cycleOf m s) (cycleOf m t) ↔
      readKey m G t = readKey m F s ∨ readKey m G t = exchange m (readKey m F s) := by
  rw [actual_cycle h, actual_cycle g, same_iff, recovered h, recovered g, exchange_key,
    key_injective.eq_iff, key_injective.eq_iff]

private def variations (hm : 4 ≤ m) (i : Nat) : Split m :=
  ⟨if i=1 then 1 else 0, if i=2 then 1 else 0, if i=3 then 1 else 0,
   m-3-(if i=1 then 1 else 0),m-2-(if i=2 then 1 else 0),m-(if i=3 then 1 else 0),
   by split <;> omega, by split <;> omega, by split <;> omega⟩

private def stable (hm : 4 ≤ m) (p : Cell) (i : Nat) :=
  (seed (variations hm 0)).symbols p = (seed (variations hm i)).symbols p

private theorem two_unchanged (hm : 4 ≤ m) (p : Cell) :
    (stable hm p 1 ∧ stable hm p 2) ∨ (stable hm p 1 ∧ stable hm p 3) ∨
      (stable hm p 2 ∧ stable hm p 3) := by
  unfold stable
  simp only [seed]
  split
  · unfold paint
    split <;> simp [variations]
  · simp

private theorem different (hm : 4 ≤ m) (i : Nat) (hi : i=1 ∨ i=2 ∨ i=3) :
    ¬ Same (physical (variations hm 0)) (physical (variations hm i)) := by
  rw [physical_eq,physical_eq,same_iff]
  rintro (h|h)
  all_goals
    have c := congrArg key h
    rcases hi with rfl|rfl|rfl <;> simp [key,Split.flip,variations] at c <;> omega

/-- No pair of sites, even chosen anywhere on the grid, distinguishes all the
    orders of the standard finite seeds when the length is at least six. -/
theorem two_insufficient (hm : 4 ≤ m) (p q : Cell) :
    ∃ d e : Split m, (seed d).symbols p = (seed e).symbols p ∧
      (seed d).symbols q = (seed e).symbols q ∧ ¬ Same (physical d) (physical e) := by
  have pick : ∃ i, (i=1 ∨ i=2 ∨ i=3) ∧ stable hm p i ∧ stable hm q i := by
    rcases two_unchanged hm p with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩ <;>
      rcases two_unchanged hm q with ⟨x,y⟩|⟨x,z⟩|⟨y,z⟩
    all_goals
      first
      | exact ⟨1,by decide,a,x⟩
      | exact ⟨2,by decide,b,y⟩
      | exact ⟨3,by decide,c,z⟩
  obtain ⟨i,hi,hp,hq⟩ := pick
  exact ⟨_,_,hp,hq,different hm i hi⟩

def fiveKey (F : Frame) (s : State) : Nat × Nat :=
  (2-s.symbols (F.place (-1,-4)),3-s.symbols (F.place (3,-2)))

theorem two_at_five {d : Split 3} (h : Entry d F s) :
    (0, fiveKey F s) = key d := by
  have r := congrArg Prod.snd (recovered h)
  have u := d.aa
  change fiveKey F s = (d.b,d.c) at r
  rw [r]
  unfold key
  rw [show d.a=0 by omega]

private def z5 : Split 3 := ⟨0,0,0,0,1,3,rfl,rfl,rfl⟩
private def b5 : Split 3 := ⟨0,1,0,0,0,3,rfl,rfl,rfl⟩
private def c5 : Split 3 := ⟨0,0,1,0,1,2,rfl,rfl,rfl⟩

theorem one_insufficient (p : Cell) :
    ∃ d e : Split 3, (seed d).symbols p = (seed e).symbols p ∧
      ¬ Same (physical d) (physical e) := by
  have a : (seed z5).symbols p = (seed b5).symbols p ∨
           (seed z5).symbols p = (seed c5).symbols p := by
    simp only [seed]
    split
    · unfold paint
      split <;> simp [z5,b5,c5]
    · simp
  rcases a with h|h
  · refine ⟨z5,b5,h,?_⟩
    rw [physical_eq,physical_eq,same_iff]
    rintro (e|e) <;> have k := congrArg key e <;> revert k <;> decide
  · refine ⟨z5,c5,h,?_⟩
    rw [physical_eq,physical_eq,same_iff]
    rintro (e|e) <;> have k := congrArg key e <;> revert k <;> decide

end TurmiteLean.Highways.SingleRight.Second.Atlas
