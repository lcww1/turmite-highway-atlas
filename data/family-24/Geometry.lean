import TurmiteLean.Orders

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas

variable {m : Nat}

abbrev Pose := Cell × Side
abbrev Tag := Int × Bool × Int

/-- Orient each edge towards increasing y-x. Record its lower diagonal,
    its vertical flag and the parity of x at its lower endpoint. -/
def tag (e : LatticeHalfEdge) : Tag :=
  let (x,y) := e.cell
  match e.side with
  | .north => (y-x,true,x%2)
  | .south => (y-x-1,true,x%2)
  | .west => (y-x,false,x%2)
  | .east => (y-x-1,false,(x+1)%2)

theorem undirected (e : LatticeHalfEdge) : tag (cross e) = tag e := by
  rcases e with ⟨⟨x,y⟩,h⟩
  cases h <;> simp [tag,cross,Side.opposite,neighbour] <;> omega

def dir (p : Pose) (r : Bool) := if r then Parity.turnRight p.2 else Parity.turnLeft p.2
def hop (p : Pose) (r : Bool) : Pose := (neighbour p.1 (dir p r),dir p r)

def finish (p : Pose) : List Bool → Pose
  | [] => p
  | t::ts => finish (hop p t) ts

def tags (p : Pose) : List Bool → List Tag
  | [] => []
  | t::ts => tag ⟨p.1,dir p t⟩ :: tags (hop p t) ts

theorem finish_add (p : Pose) (x y : List Bool) :
    finish p (x++y) = finish (finish p x) y := by
  induction x generalizing p with
  | nil => rfl
  | cons t x ih => simp [finish,ih]

theorem tags_add (p : Pose) (x y : List Bool) :
    tags p (x++y) = tags p x ++ tags (finish p x) y := by
  induction x generalizing p with
  | nil => rfl
  | cons t x ih => simp [finish,tags,ih]

def pose (s : State) : Pose := (s.cell,s.heading)
theorem hop_mark (m : Nat) (s : State) :
    hop (pose s) (mark m s) = pose (step (word m) s) := by
  by_cases h : s.read = m <;>
    simp [hop,pose,dir,mark,step,State.read,turn_rule,Parity.turn] at * <;> simp [h]

theorem trace_finish (m : Nat) (s : State) (i : Nat) :
    finish (pose s) (trace m s i) = pose (run m s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [trace,finish_add,ih,finish,finish,hop_mark]; rfl

/-- Read the undirected edges directly from the physical states. -/
def physicalTags (m : Nat) (s : State) : Nat → List Tag
  | 0 => []
  | i+1 => physicalTags m s i ++ [tag ⟨(run m s i).cell,(run m s (i+1)).heading⟩]

theorem trace_tags (m : Nat) (s : State) (i : Nat) :
    tags (pose s) (trace m s i) = physicalTags m s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := congrArg Prod.snd (hop_mark m (run m s i))
    change dir (pose (run m s i)) _ = (run m s (i+1)).heading at h
    rw [trace,tags_add,ih,trace_finish,tags,tags,h,physicalTags]; rfl

def lap := [false,false,false,false]

theorem finish_lap (p : Pose) : finish p lap = p := by
  rcases p with ⟨⟨x,y⟩,h⟩
  cases h <;> simp [finish,lap,hop,dir,Parity.turnLeft,neighbour]

/-- One representative of a positive number of identical square laps. -/
def clip (n : Nat) := if n<4 then n else 4+n%4

theorem clip_run (n : Nat) (p : Pose) (ts : List Bool) (t : Tag) :
    t ∈ tags p (List.replicate n false ++ ts) ↔
    t ∈ tags p (List.replicate (clip n) false ++ ts) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases h : n<8
    · rw [show clip n = n by unfold clip; split <;> omega]
    have eq := ih (n-4) (by omega) p
    rw [show clip n = clip (n-4) by unfold clip; split <;> split <;> omega,← eq]
    have a : List.replicate n false = lap ++ List.replicate (n-4) false := by
      rw [show n = (n-4)+4 by omega]
      simp [lap,List.replicate_succ]
    have b : List.replicate (n-4) false = lap ++ List.replicate (n-8) false := by
      rw [show n-4 = (n-8)+4 by omega]
      simp [lap,List.replicate_succ]
    rw [a,b]
    simp only [List.append_assoc,tags_add,finish_lap,List.mem_append]
    exact or_self_left

theorem clip_gaps (xs : List Nat) (p : Pose) (t : Tag) :
    t ∈ tags p (encode xs) ↔ t ∈ tags p (encode (xs.map clip)) := by
  induction xs generalizing p with
  | nil => rfl
  | cons k xs ih =>
    simp only [List.map_cons,encode,tags,List.mem_cons]
    rw [clip_run k]
    simp only [tags_add,List.mem_append]
    rw [ih]

def mask (a b c : Bool) : List Nat :=
  [0,0,1,2,4,4,4,4,2,4,if a then 6 else 2,2,4,4,if b then 4 else 0,
   4,1,4,2,1,4,if c then 4 else 0,if c then 4 else 0,1,6,4,0,1,4]

theorem clip_mask (d : Split m) :
    (gaps d).map clip = mask (decide (0<d.a)) (decide (0<d.b)) (decide (0<d.c)) := by
  have hm := d.aa
  have four (v : Nat) : clip (4*v) = if 0<v then 4 else 0 := by
    unfold clip; split <;> split <;> omega
  have six (v : Nat) : clip (4*v+2) = if 0<v then 6 else 2 := by
    unfold clip; split <;> split <;> omega
  have h : 0<m-1 := by omega
  have j : 0<m := by omega
  simp [gaps,mask,six,four,h,j]
  decide

abbrev Flags := Bool × Bool × Bool

def flags (d : Split m) : Flags := (decide (0<d.a),decide (0<d.b),decide (0<d.c))

def allowed (x y : Flags) : Bool :=
  (x.2.2 || y.2.2) && (x.2.1 || y.2.1) && (x.1 || y.1 || !(x.2.1 && y.2.1))

theorem valid (d : Split m) : allowed (flags d) (flags d.flip) := by
  have ha := d.aa
  have hb := d.bb
  have hc := d.cc
  have one : 0<d.c ∨ 0<d.C := by omega
  have two : 0<d.b ∨ 0<d.B := by omega
  have three : 0<d.a ∨ 0<d.A ∨ d.b=0 ∨ d.B=0 := by omega
  unfold allowed
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases one with h|h <;> simp [flags,Split.flip,h]
  · rcases two with h|h <;> simp [flags,Split.flip,h]
  · rcases three with h|h|h|h <;> simp [flags,Split.flip,h]

def eight : List Flags :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem eight_mem (x : Flags) : x ∈ eight := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def cases33 := (eight.flatMap fun x => eight.map fun y => (x,y)).filter fun t => allowed t.1 t.2

theorem cases_count : cases33.length = 33 ∧ cases33.Nodup := by decide +kernel

theorem listed (d : Split m) : (flags d,flags d.flip) ∈ cases33 :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,eight_mem _, List.mem_map.mpr ⟨_,eight_mem _,rfl⟩⟩,valid d⟩

def pattern (x : Flags) := mask x.1 x.2.1 x.2.2

def axis (x : Int) := [(x,false),(x,true)]
def strip := ([-6,-5,-4,-3,-2,-1,0,1,2,3,4,5] : List Int).flatMap axis
def both : List Tag := strip.flatMap fun v => [(v.1,v.2,0),(v.1,v.2,1)]
def initial : Pose := ((0,0),.east)
def middle : Pose := ((1,1),.east)

theorem strip_size : strip.Nodup ∧ strip.length = 24 ∧ both.Nodup ∧ both.length = 48 := by
  decide +kernel

def within (a b : List Tag) : Bool := a.all fun e => b.contains e

theorem within_spec {a b : List Tag} : within a b ↔ ∀ e ∈ a, e ∈ b := by
  simp [within]

def covers (x : Flags) (p : Pose) : Bool :=
  let l := tags p (encode (pattern x))
  within l both && (!x.2.2 || within both l)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
theorem check_initial : eight.all (fun x => covers x initial && decide (finish initial (encode (pattern x)) = middle)) = true := by
  decide +kernel
theorem check_middle : eight.all (fun x => covers x middle) = true := by
  decide +kernel

theorem reduced_complete (x y : Flags) (hyp : allowed x y)
    (t : Tag) :
    t ∈ tags initial (encode (pattern x) ++ encode (pattern y)) ↔ t ∈ both := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp check_initial x (eight_mem x))
  have c := List.all_eq_true.mp check_middle y (eight_mem y)
  rw [tags_add,of_decide_eq_true b,List.mem_append]
  obtain ⟨il,ir⟩ := Bool.and_eq_true _ _ |>.mp a
  obtain ⟨jl,jr⟩ := Bool.and_eq_true _ _ |>.mp c
  constructor
  · rintro (h|h)
    · exact within_spec.mp il _ h
    · exact within_spec.mp jl _ h
  · intro ht
    have pos : x.2.2 || y.2.2 := by
      exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hyp).1).1
    rcases Bool.or_eq_true _ _ |>.mp pos with h|h
    · simp [h] at ir
      exact Or.inl (within_spec.mp ir t ht)
    · simp [h] at jr
      exact Or.inr (within_spec.mp jr t ht)

theorem all_cases (pair : Flags × Flags) (h : pair ∈ cases33) (t : Tag) :
    t ∈ tags initial (encode (pattern pair.1) ++ encode (pattern pair.2)) ↔ t ∈ both :=
  reduced_complete _ _ (List.mem_filter.mp h).2 t

theorem physical_edges (d : Split m) (t : Tag) :
    t ∈ physicalTags m (seed d) (80*(m+2)-68) ↔ t ∈ both := by
  rw [← trace_tags]
  change t ∈ tags initial (physical d) ↔ _
  rw [physical_eq,turns,block,block,← encode_append,clip_gaps,List.map_append,
      clip_mask,clip_mask,encode_append]
  exact all_cases _ (listed d) _

/-- Both parity classes occur exactly on the 24 distinct one-cell labels. -/
theorem shortest (d : Split m) (k : Int) (v : Bool) (x : Int) :
    (k,v,x%2) ∈ physicalTags m (seed d) (80*(m+2)-68) ↔ (k,v) ∈ strip := by
  rw [physical_edges,both,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    simp at he
    rcases he with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> exact hm
  · intro h
    refine ⟨(k,v),h,?_⟩
    simp
    omega

theorem one_translation (d : Split m) (k : Int) (v : Bool) (x : Int) :
    (k,v,(x+1)%2) ∈ physicalTags m (seed d) (80*(m+2)-68) ↔
    (k,v,x%2) ∈ physicalTags m (seed d) (80*(m+2)-68) := by
  rw [shortest,shortest]

/-- A translation preserves this periodic edge set exactly when it is
    diagonal. Consequently the shortest forward translation is (1,1). -/
theorem translations (d : Split m) (u v : Int) :
    (∀ (x k : Int) (a : Bool),
      (k+(v-u),a,(x+u)%2) ∈ physicalTags m (seed d) (80*(m+2)-68) ↔
      (k,a,x%2) ∈ physicalTags m (seed d) (80*(m+2)-68)) ↔ u = v := by
  simp only [shortest]
  refine ⟨fun h => ?_, ?_⟩
  · have lo := (h 0 (-6) false).mpr (by decide)
    have hi := (h 0 5 false).mpr (by decide)
    simp [strip,axis] at lo hi
    omega
  · rintro rfl x k a
    simp

private def signatures (m : Nat) :=
  (allSplits m).map fun d => (flags d, flags d.flip)

/-- The 33 bounds are tight. Lengths five and seven realise all signatures. -/
theorem realised (p : Flags × Flags) (h : p ∈ cases33) :
    ∃ k, (k=3 ∨ k=5) ∧ ∃ d : Split k, (flags d, flags d.flip) = p := by
  have all : cases33.all (fun v => (signatures 3 ++ signatures 5).contains v) = true := by
    decide +kernel
  have mem := List.all_eq_true.mp all p h
  change (signatures 3 ++ signatures 5).contains p = true at mem
  rw [List.contains_iff_mem,List.mem_append] at mem
  rcases mem with mem|mem
  · obtain ⟨d,_,eq⟩ := List.mem_map.mp mem
    exact ⟨3,Or.inl rfl,d,eq⟩
  · obtain ⟨d,_,eq⟩ := List.mem_map.mp mem
    exact ⟨5,Or.inr rfl,d,eq⟩

/-- Reconstruct either orientation via its lower endpoint. -/
def edge (x k : Int) (v : Bool) : LatticeHalfEdge :=
  ⟨(x,x+k),if v then .north else .west⟩

theorem canonical (e : LatticeHalfEdge) :
    ∃ x k v, (e = edge x k v ∨ cross e = edge x k v) ∧ tag e = (k,v,x%2) := by
  rcases e with ⟨⟨x,y⟩,s⟩
  cases s
  · exact ⟨x,y-x,true, Or.inl (by simp [edge]; omega),rfl⟩
  · exact ⟨x+1,y-x-1,false,Or.inr (by simp [edge,cross,neighbour,Side.opposite]; omega),rfl⟩
  · exact ⟨x,y-x-1,true,Or.inr (by simp [edge,cross,neighbour,Side.opposite]; omega),rfl⟩
  · exact ⟨x,y-x,false, Or.inl (by simp [edge]; omega),rfl⟩

theorem exact_period_quotient (x y k j : Int) (v w : Bool) :
    tag (edge x k v) = tag (edge y j w) ↔
      k = j ∧ v = w ∧ ∃ a : Int, y = x + 2*a := by
  have calcTag (b i : Int) (flag : Bool) : tag (edge b i flag) = (i,flag,b%2) := by
    cases flag <;> simp [tag,edge] <;> omega
  rw [calcTag,calcTag]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hk,hv,hx⟩
    exact ⟨hk,hv,(y-x)/2,by omega⟩
  · rintro ⟨hk,hv,a,ha⟩
    exact ⟨hk,hv,by omega⟩

/-- The geometric result for the same seeded walk as the order count. -/
theorem drawing (n : Nat) (hn : 5 ≤ n) (d : Split (n-2)) :
    Highway (run (n-2) (seed d)) (80*n-68) (2,2) ∧
    strip.Nodup ∧ strip.length = 24 ∧
    ∀ (k : Int) (v : Bool) (x : Int),
      (k,v,x%2) ∈ physicalTags (n-2) (seed d) (80*n-68) ↔ (k,v) ∈ strip := by
  have hw := least_period (seed_entry d)
  have hh := shortest d
  rw [show n-2+2=n by omega] at hw hh
  exact ⟨hw,strip_size.1,strip_size.2.1,hh⟩
end TurmiteLean.Highways.SingleRight.Second.Atlas
