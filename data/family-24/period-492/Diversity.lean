import TurmiteLean.Completion

/-! A free binary tail for any attained order. Every choice of k
letters survives unchanged, with just the final letter reserved for
ensuring primitivity. This gives an injection at a fixed length. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Diversity
open Reachability FreeTurn

variable {m T B k : Nat} {w : Word} {F : Frame} {d : Split m}

def fill (w : Word) (B : Nat) (s : Fin k → Rotor) (last : Rotor) : Word :=
  ⟨(List.range (B+k+1)).map (fun j =>
     if j < B then letter w j else if h : j-B < k then s ⟨j-B,h⟩ else last),
     by intro h; have := congrArg List.length h; simp at this⟩

theorem length (w : Word) (B : Nat) (s : Fin k → Rotor) (last : Rotor) :
    (fill w B s last).turns.length = B+k+1 := by simp [fill]

theorem at_j (w : Word) (B : Nat) (s : Fin k → Rotor) (last : Rotor)
    {j : Nat} (hj : j < B+k+1) :
    letter (fill w B s last) j =
     if j < B then letter w j else if h : j-B < k then s ⟨j-B,h⟩ else last := by
  rw [letter,length,Nat.mod_eq_of_lt hj]
  simp [fill,hj]

theorem keeps (w : Word) (B : Nat) (s : Fin k → Rotor) (last : Rotor) :
    Agrees w (fill w B s last) B := by
  intro j hj
  rw [at_j _ _ _ _ (by omega),ite_eq_left hj]

theorem payload (w : Word) (B : Nat) (s : Fin k → Rotor) (last : Rotor) (i : Fin k) :
    letter (fill w B s last) (B+i.val) = s i := by
  rw [at_j _ _ _ _ (by omega)]
  simp [show ¬B+i.val < B by omega,i.isLt]

theorem either (w : Word) (B : Nat) (s : Fin k → Rotor) :
    Primitive (fill w B s .left) ∨ Primitive (fill w B s .right) := by
  apply Completion.one_primitive (length w B s _) (length w B s _)
  · intro j hj
    by_cases h : j < B
    · exact (keeps w B s _ j h).symm.trans (keeps w B s _ j h)
    · rw [at_j _ _ _ _ (by omega),at_j _ _ _ _ (by omega)]
      simp [show j-B < k by omega]
  · rw [at_j _ _ _ _ (by omega),at_j _ _ _ _ (by omega)]
    simp [show ¬B+k < B by omega]

/-- Both choices are explicit. The function may take L whenever it works. -/
noncomputable def finishWith (w : Word) (B : Nat) (s : Fin k → Rotor) : Rotor :=
  open Classical in if Primitive (fill w B s .left) then .left else .right

noncomputable def encode (w : Word) (B : Nat) (s : Fin k → Rotor) : Word :=
  fill w B s (finishWith w B s)

theorem injective (w : Word) (B : Nat) (s t : Fin k → Rotor)
    (h : encode w B s = encode w B t) : s = t := by
  funext i
  have e := congrArg (fun v => letter v (B+i.val)) h
  simp only [encode,payload] at e
  exact e

def Many (d : Split m) (T : Nat) (F : Frame) (B k : Nat) : Prop :=
  ∃ f : (Fin k → Rotor) → Word,
    (∀ s t, f s = f t → s = t) ∧
    ∀ s, (f s).turns.length = B+k+1 ∧ Primitive (f s) ∧
      AlignedWalk (f s) d T F ∧ Highway (fun i => orbit (f s) (T+i)) (Lift.period m) (twice F.unit)

theorem many (a : RawEntry w d T F) (c : Lift.Compatible m w) (b : limit m ≤ B)
    (u : Covers w T B) (k : Nat) : Many d T F B k := by
  refine ⟨encode w B,injective w B,?_⟩
  intro s
  have p : Primitive (encode w B s) := by
    unfold encode finishWith
    split
    · assumption
    · exact (either w B s).resolve_left (by assumption)
  have ⟨a',c'⟩ := extend a c b u (keeps w B s (finishWith w B s))
  exact ⟨length _ _ _ _,p,Reachability.realised a'.lift c',Lift.carried a'.lift c'⟩

theorem measured (a : Lift.Entry w T F d) (c : Lift.Compatible m w)
    (h : ∀ p, FreeTurn.count w p T ≤ B) (b : limit m ≤ B) (l : B < w.turns.length)
    (k : Nat) : Many d T F B k :=
  many (Balance.raw a h b l) c b (Balance.covered h) k

theorem any_realised (a : AlignedWalk w d T F) :
    ∃ U G B, ∀ k, Many d U G B k := by
  obtain ⟨r,h⟩ := attained a
  let U := T+r*Lift.period m
  have coverage : Covers w U (U+limit m) :=
    fun i hi => Nat.lt_of_lt_of_le (covers_clock w U i hi) (by omega)
  exact ⟨U,_,U+limit m,many h a.compatible (by omega) coverage⟩

#print axioms many
#print axioms measured
#print axioms any_realised
end TurmiteLean.Highways.SingleRight.Second.Atlas.Diversity
