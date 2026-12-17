import Diversity

/-! A finite specification in terms of turns alone. An itinerary is
indexed by clock, its requests by the number of previous departures
at the current cell. The two indices play different roles. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Itinerary
open Lift FreeTurn Reachability
variable {m T L : Nat} {w : Word} {F : Frame} {d : Split m} {s : Nat → Rotor}

/-- Literal turn instructions, independent of any cyclic rule. -/
def travel (s : Nat → Rotor) : Nat → State
  | 0 => blank
  | i+1 =>
    let q := travel s i
    let h := Parity.turn (s i) q.heading
    ⟨neighbour q.cell h,h,put q.symbols q.cell (q.read+1)⟩

def rank (s : Nat → Rotor) (i : Nat) := (travel s i).read

def Together (w : Word) (s : Nat → Rotor) (i : Nat) : Prop :=
  (orbit w i).cell = (travel s i).cell ∧ (orbit w i).heading = (travel s i).heading ∧
  ∀ p, FreeTurn.count w p i = (travel s i).symbols p

theorem march (a : ∀ i < T, Together w s i → letter w (rank s i) = s i) :
    ∀ i ≤ T, Together w s i := by
  intro i hi
  induction i with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ i ih =>
    have b := ih (by omega)
    have c : w.turns[(orbit w i).read]?.getD .left = s i := by
      rw [State.read,symbol,b.1,b.2.2]
      exact a i hi b
    refine ⟨?_,?_,?_⟩
    · simp only [orbit,step,travel,c,b.1,b.2.1]
    · simp only [orbit,step,travel,c,b.2.1]
    · intro p
      simp only [travel,FreeTurn.count,put,b.1,b.2.2,State.read]
      split <;> simp_all

def actual (w : Word) (i : Nat) := letter w (FreeTurn.count w (orbit w i).cell i)

theorem follows_actual (w : Word) (T : Nat) : ∀ i ≤ T, Together w (actual w) i := by
  apply march
  intro i _ h
  rw [actual,h.1,h.2.2]
  rfl

structure Goal (s : Nat → Rotor) (d : Split m) (T : Nat) (F : Frame) : Prop where
  cell : (travel s T).cell = F.place (0,0)
  face : (travel s T).heading = F.dir .east
  visits : ∀ p, zone p → (travel s T).symbols (F.place p) = prior d p

def Request (s : Nat → Rotor) (m T j : Nat) (r : Rotor) : Prop :=
  (j < limit m ∧ r = needed m j) ∨ ∃ i < T, j = rank s i ∧ r = s i

def Consistent (s : Nat → Rotor) (m T L : Nat) : Prop :=
  ∀ i j a b, Request s m T i a → Request s m T j b → i%L = j%L → a = b

def Obeys (w : Word) (s : Nat → Rotor) (m T : Nat) : Prop :=
  ∀ j r, Request s m T j r → letter w j = r

theorem no_conflict (h : Obeys w s m T) : Consistent s m T w.turns.length := by
  intro i j a b ha hb e
  rw [← h i a ha,← h j b hb,letter,letter,e]

/-- Choose L on unrequested residues. -/
noncomputable def pick (s : Nat → Rotor) (m T L i : Nat) : Rotor :=
  open Classical in
  if ∃ j, Request s m T j .right ∧ j%L = i then .right else .left

noncomputable def compile (s : Nat → Rotor) (m T L : Nat) (pos : 0 < L) : Word :=
  ⟨(List.range L).map (pick s m T L), by intro e;have := congrArg List.length e;simp at this;omega⟩

theorem length (s : Nat → Rotor) (m T L : Nat) (pos : 0 < L) :
    (compile s m T L pos).turns.length = L := by simp [compile]

theorem implement (h : Consistent s m T L) (pos : 0 < L) :
    Obeys (compile s m T L pos) s m T := by
  intro i r req
  rw [letter,length]
  have e : (compile s m T L pos).turns[i%L]?.getD .left = pick s m T L (i%L) := by
    simp [compile,Nat.mod_lt i pos]
  rw [e,pick]
  split
  · rename_i yes
    obtain ⟨j,a,b⟩ := yes
    exact h _ _ _ _ a req b
  · rename_i no
    cases r with
    | left => rfl
    | right => exact False.elim (no ⟨i,req,rfl⟩)

theorem criterion (pos : 0 < L) :
    (∃ w : Word, w.turns.length = L ∧ Obeys w s m T) ↔ Consistent s m T L := by
  constructor
  · rintro ⟨w,rfl,h⟩
    exact no_conflict h
  · intro h
    exact ⟨_,length s m T L pos,implement h pos⟩

theorem arrives (h : Obeys w s m T) (g : Goal s d T F) :
    Compatible m w ∧ RawEntry w d T F := by
  have z : Together w s T :=
    march (fun i hi _ => h _ _ (.inr ⟨i,hi,rfl,rfl⟩)) T (by omega)
  refine ⟨?_,z.1.trans g.cell,z.2.1.trans g.face,?_⟩
  · intro j hj
    rw [turn_rule]
    exact h j (needed m j) (.inl ⟨hj,rfl⟩)
  · intro p hp
    exact (z.2.2 _).trans (g.visits p hp)

theorem from_orbit (h : Compatible m w) (g : RawEntry w d T F) :
    Goal (actual w) d T F ∧ Obeys w (actual w) m T := by
  have z := follows_actual w T T (Nat.le_refl T)
  refine ⟨⟨z.1.symm.trans g.cell,z.2.1.symm.trans g.face,?_⟩,?_⟩
  · intro p hp
    exact (z.2.2 _).symm.trans (g.visits p hp)
  · intro j r a
    rcases a with ⟨hj,rfl⟩ | ⟨i,hi,rfl,rfl⟩
    · have b := h j hj
      rw [turn_rule] at b
      exact b
    · have e := follows_actual w T i (by omega)
      rw [actual,e.1,e.2.2]
      rfl

theorem fixed_length (d : Split m) (L : Nat) (pos : 0 < L) :
    (∃ (w : Word) (T : Nat) (F : Frame), w.turns.length = L ∧ AlignedWalk w d T F) ↔
    ∃ s T F, Goal s d T F ∧ Consistent s m T L := by
  constructor
  · rintro ⟨w,T,F,rfl,a⟩
    obtain ⟨r,g⟩ := attained a
    obtain ⟨z,u⟩ := from_orbit a.compatible g
    exact ⟨_,_,_,z,no_conflict u⟩
  · rintro ⟨s,T,F,g,h⟩
    obtain ⟨w,l,o⟩ := (criterion pos).mpr h
    obtain ⟨c,a⟩ := arrives o g
    exact ⟨w,T,F,l,Reachability.realised a.lift c⟩

/-- No two events of the same unwrapped rank can request different turns. -/
def Local (s : Nat → Rotor) (m T : Nat) :=
  ∀ j a b, Request s m T j a → Request s m T j b → a = b

theorem bound (s : Nat → Rotor) (i : Nat) (p : Cell) : (travel s i).symbols p ≤ i := by
  induction i generalizing p with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    simp only [travel,put,State.read]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih _)

theorem local_compiles (a : Local s m T) : Consistent s m T (limit m+T) := by
  have b (j r) (h : Request s m T j r) : j < limit m + T := by
    rcases h with ⟨e,_⟩ | ⟨i,l,rfl,_⟩
    · omega
    · have q : rank s i ≤ i := bound s i _
      omega
  intro i j u v p q e
  rw [Nat.mod_eq_of_lt (b _ _ p),Nat.mod_eq_of_lt (b _ _ q)] at e
  subst j
  exact a _ _ _ p q

/-- No rule or length appears on the right. Only the first T turns matter. -/
theorem free_length (d : Split m) :
    (∃ (w : Word) (T : Nat) (F : Frame), AlignedWalk w d T F) ↔
    ∃ s T F, Goal s d T F ∧ Local s m T := by
  constructor
  · rintro ⟨w,T,F,h⟩
    obtain ⟨r,g⟩ := attained h
    obtain ⟨z,u⟩ := from_orbit h.compatible g
    exact ⟨_,_,_,z,fun i a b p q => (u i a p).symm.trans (u i b q)⟩
  · rintro ⟨s,T,F,g,h⟩
    have pos : 0 < limit m + T := by unfold limit;omega
    obtain ⟨c,a⟩ := arrives (implement (local_compiles h) pos) g
    exact ⟨_,_,_,Reachability.realised a.lift c⟩

def Feasible (d : Split m) (B : Nat) :=
  ∃ (s : Nat → Rotor) (T : Nat) (F : Frame), Goal s d T F ∧ Local s m T ∧ limit m+T ≤ B

theorem finite_union (ds : List (Split m)) (h : ∀ d : Split m, ∃ s T F, Goal s d T F ∧ Local s m T) :
    ∃ B, ∀ d ∈ ds, Feasible d B := by
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨b,f⟩ := ih
    obtain ⟨s,T,F,g,u⟩ := h d
    refine ⟨max b (limit m+T),?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | he
    · exact ⟨s,T,F,g,u,by omega⟩
    · obtain ⟨t,j,f',p,q,l⟩ := f _ he
      exact ⟨t,j,f',p,q,by omega⟩

/-- For any fixed reference length, individual finite itineraries are
equivalent to a single uniform bound with arbitrary binary payloads. -/
theorem common (m : Nat) :
    (∀ d : Split m, ∃ s T F, Goal s d T F ∧ Local s m T) ↔
    ∃ B, ∀ d : Split m, ∃ T F, ∀ k, Diversity.Many d T F B k := by
  constructor
  · intro h
    obtain ⟨B,p⟩ := finite_union (allSplits m) h
    refine ⟨B,?_⟩
    intro d
    obtain ⟨s,T,F,g,u,l⟩ := p _ (all_mem d)
    have pos : 0 < limit m+T := by unfold limit;omega
    obtain ⟨c,a⟩ := arrives (implement (local_compiles u) pos) g
    have b : Covers (compile s m T (limit m+T) pos) T B :=
      fun j hj => Nat.lt_of_lt_of_le (covers_clock _ _ j hj) (by omega)
    exact ⟨T,F,Diversity.many a c (by omega) b⟩
  · rintro ⟨B,h⟩ d
    obtain ⟨T,F,p⟩ := h d
    obtain ⟨f,_,e⟩ := p 0
    exact (free_length d).mp ⟨_,T,F,(e (fun _ => .left)).2.2.1⟩

#print axioms fixed_length
#print axioms free_length
#print axioms common
end TurmiteLean.Highways.SingleRight.Second.Atlas.Itinerary
