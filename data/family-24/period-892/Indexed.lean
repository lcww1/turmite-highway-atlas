import FreeRanks

/-! A sparse trie avoids traversing the full update history for each lookup. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks.Indexed
open FreeTurn (Line Board const plus times p1 p2 p3 limit init)
def digit : Nat → List Bool → List Bool
  | 0, xs => false::xs
  | n+1, xs => true::digit n xs

theorem decode {a b : Nat} {x y : List Bool} (e : digit a x = digit b y) :
    a=b ∧ x=y := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [digit]
  | succ a ih =>
    cases b with
    | zero => simp [digit] at e
    | succ b =>
      simp only [digit,List.cons.injEq,true_and] at e
      exact ⟨congrArg Nat.succ (ih e).1,(ih e).2⟩

def key (p : Cell) :=
  digit p.1.toNat (digit (-p.1).toNat (digit p.2.toNat (digit (-p.2).toNat [])))

theorem key_inj (x y : Cell) : key x = key y ↔ x=y := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  obtain ⟨a,e⟩ := decode e
  obtain ⟨b,e⟩ := decode e
  obtain ⟨c,e⟩ := decode e
  obtain ⟨d,_⟩ := decode e
  exact Prod.ext (by omega) (by omega)

inductive Store where
  | nil
  | node (v : Line) (a b : Store)

def Store.get : Store → List Bool → Line
  | .nil, _ => const 0
  | .node v _ _, [] => v
  | .node _ a _, false::r => a.get r
  | .node _ _ b, true::r => b.get r

def Store.set : Store → List Bool → Line → Store
  | .nil, [], x => .node x .nil .nil
  | .nil, false::r, x => .node (const 0) (Store.nil.set r x) .nil
  | .nil, true::r, x => .node (const 0) .nil (Store.nil.set r x)
  | .node _ a b, [], x => .node x a b
  | .node v a b, false::r, x => .node v (a.set r x) b
  | .node v a b, true::r, x => .node v a (b.set r x)
termination_by structural _ r _ => r

theorem readback (s : Store) (a b : List Bool) (x : Line) :
    (s.set a x).get b = if b=a then x else s.get b := by
  induction a generalizing s b with
  | nil =>
    cases b with
    | nil => cases s <;> simp [Store.set,Store.get]
    | cons j b => cases j <;> cases s <;> simp [Store.set,Store.get]
  | cons i a ih =>
    cases b with
    | nil => cases i <;> cases s <;> simp [Store.set,Store.get]
    | cons j b =>
      cases i <;> cases j <;> cases s <;> simp [Store.set,Store.get,ih]

structure Fast where
  pos : Cell
  dir : Side
  time : Line
  g : Store

def view (s : Fast) : Board := ⟨s.pos,s.dir,s.time,fun x => s.g.get (key x)⟩

def walk (s : Fast) (r : Rotor) : Fast :=
  let e := Parity.turn r s.dir
  ⟨neighbour s.pos e,e,s.time.tick,s.g.set (key s.pos) (s.g.get (key s.pos)).tick⟩

theorem travel (s : Fast) (r : Rotor) : view (walk s r) = move (view s) r := by
  simp [walk,view,move,readback,key_inj]
  funext x
  by_cases h : x=s.pos <;> simp [h]

def act (s : Fast) : Op → Fast
  | .fresh _ r => walk s r
  | .left _ => walk s .left
  | .right _ => walk s .right
  | .squares q _ _ _ _ =>
    let update (g : Store) (p : Cell) := g.set (key p) (plus (s.g.get (key p)) q)
    let p := s.pos
    let h := s.dir
    ⟨p,h,s.time.addLaps q,update (update (update (update s.g p) (p1 p h)) (p2 p h)) (p3 p h)⟩

theorem project (s : Fast) (a : Op) : view (act s a) = next (view s) a := by
  cases a with
  | fresh _ _ | left _ | right _ => exact travel _ _
  | squares q i j u v =>
    simp only [view,act,next,readback,key_inj]
    congr 1
    funext x
    by_cases h3 : x=p3 s.pos s.dir
    · simp [h3]
    by_cases h2 : x=p2 s.pos s.dir
    · rw [ite_eq_right h3];simp [h2]
    by_cases h1 : x=p1 s.pos s.dir
    · rw [ite_eq_right h3,ite_eq_right h2];simp [h1]
    rw [ite_eq_right h3,ite_eq_right h2,ite_eq_right h1]
    by_cases h0 : x=s.pos <;> simp [h3,h2,h1,h0]

def run (f : List Rotor) (n : Line) (s : Fast) : List Op → Option Fast
  | [] => some s
  | a::r => if valid f n (view s) a then run f n (act s a) r else none

theorem equiv (f : List Rotor) (n : Line) (s : Fast) (r : List Op) :
    (run f n s r).map view = execute f n (view s) r := by
  induction r generalizing s with
  | nil => rfl
  | cons a r ih =>
    rw [run,execute]
    split
    · rw [ih,project]
    · rfl

def start : Fast := ⟨(0,0),.north,const 0,.nil⟩
def test (f : List Rotor) (n : Line) (xs : List Op) (t : Line) (p : Cell) (h : Side) : Bool :=
  match run f n start xs with
  | none => false
  | some z => decide (z.pos = p ∧ z.dir = h ∧ z.time = t ∧
      (z.g.get (key z.pos)).tick.tick.tick = plus (times 6 n) (const f.length))

theorem sound {f : List Rotor} {n t : Line} {xs : List Op} {p : Cell} {h : Side}
    (e : test f n xs t p h = true) : check f n xs t p h = true := by
  unfold check
  rw [show init = view start from rfl,← equiv]
  unfold test at e
  cases a : run f n start xs <;> rw [a] at e <;> exact e
#print axioms sound
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks.Indexed
