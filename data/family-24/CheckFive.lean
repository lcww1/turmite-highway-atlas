import TurmiteLean.Highways.SingleRight.SecondHighway

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace AtlasFive


def split5 : Second.Split 3 := ⟨0,1,0,0,0,3,rfl,rfl,rfl⟩
def frame5 : Frame := ⟨(1083,-1441),.east⟩

/-- The length-five specialisation is conditional on the blank entrance. -/
theorem after_entry (h : Second.Entry split5 frame5 (orbit (word 3) 8817704198)) :
    Highway (fun i => orbit (word 3) (8817704198+i)) 332 (2,-2) :=
  Second.from_blank 8817704198 h

/-- Each admissible split gives a finite seeded highway. -/
theorem seeded (d : Second.Split 3) :
    Highway (run 3 (Second.seed d)) 332 (2,2) :=
  Second.least_period (Second.seed_entry d)

/-- Agreement on the protected rays suffices, regardless of earlier paint. -/
theorem transfer {m : Nat} {d : Second.Split m} {F : Frame} {s u : State}
    (entry : Second.Entry d F u) (hc : s.cell = u.cell) (hh : s.heading = u.heading)
    (hs : ∀ p, Second.zone p → s.symbols (F.place p) = u.symbols (F.place p)) :
    Second.Entry d F s :=
  ⟨hc.trans entry.cell, hh.trans entry.heading,
    fun p hp => (hs p hp).trans (entry.tape p hp)⟩

#print axioms after_entry
#print axioms seeded
#print axioms transfer

def choices : List (Second.Split 3) :=
  [split5, ⟨0,1,1,0,0,2,rfl,rfl,rfl⟩, ⟨0,1,2,0,0,1,rfl,rfl,rfl⟩,
   ⟨0,1,3,0,0,0,rfl,rfl,rfl⟩]

theorem exhaustive (d : Second.Split 3) : d ∈ choices ∨ d.flip ∈ choices := by
  rcases d with ⟨a,b,c,A,B,C,ha,hb,hc⟩
  have za : a = 0 := by omega
  have zA : A = 0 := by omega
  have bs : (b = 1 ∧ B = 0) ∨ (b = 0 ∧ B = 1) := by omega
  have cs : (c = 0 ∧ C = 3) ∨ (c = 1 ∧ C = 2) ∨ (c = 2 ∧ C = 1) ∨ (c = 3 ∧ C = 0) := by omega
  subst a A
  rcases bs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [choices,split5,Second.Split.flip]

theorem durations :
    choices.map (fun d => (Second.time d, Second.time d.flip)) =
    [(158,174),(166,166),(174,158),(182,150)] := by
  simp [choices, split5, Second.time_eq, Second.Split.flip]

#print axioms exhaustive
#print axioms durations

def idx (p : Cell) : Nat := (p.2 + 2127).toNat * 4082 + (p.1 + 1968).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -1968 || p.1 > 2113 || p.2 < -2127 || p.2 > 1656 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def inspect (data : ByteArray) (d : Second.Split 3) (F : Frame) (s : State) : IO Unit := do
  let mut cover : List Cell := []
  -- Local u points south. No cell on these rays beyond u = base.y + 2127
  -- can have an in-bounds, nonzero colour.
  for j in [0:13] do
    let k : Int := (j:Int) - 6
    for i in [0:((F.base.2 + 2127 + 6).toNat)] do
      let u : Int := (i:Int) - 5
      let p : Cell := (u,u+k)
      let z := F.place p
      if (decide (Second.zone p)) && symbolAt data z != 0 then cover := z :: cover
  let projected : State := {s with symbols := fun z =>
    if (decide (Second.zone (F.localCell z))) then symbolAt data z else 0}
  unless Second.checkEntry d F projected cover do throw (IO.userError "Entry rejected")
  let far := F.place (100,100)
  let bad := {projected with symbols := put projected.symbols far 1}
  if Second.checkEntry d F bad (far :: cover) then throw (IO.userError "Control accepted")
  IO.println s!"Entry {F.base} support on rays {cover.length}, altered forward cell rejected"

def verify (args : List String) : IO Unit := do
  let [snapshot,trace] := args | throw (IO.userError "Expected tape.bin and LLLRL.csv")
  let mut data ← IO.FS.readBinFile snapshot
  unless data.size == 4082*3784 do throw (IO.userError "Wrong tape dimensions")
  let rows ← IO.FS.lines trace
  unless rows.size == 333 do throw (IO.userError "Wrong period length")
  let mut s : State := ⟨(1083,-1441), .south, symbolAt data⟩
  for i in [0:333] do
    if i == 0 then inspect data split5 frame5 s
    if i == 158 then inspect data split5.flip frame5.next s
    if i == 332 then inspect data split5 frame5.next.next s
    let j := (120+i)%332
    let k : Int := ↑((120+i)/332)
    let (x,y) := s.cell
    let line := s!"{j},{x-2*k},{y+2*k},{code s.heading},{s.read}"
    unless rows[j+1]? == some line do throw (IO.userError s!"Mismatch at {i}")
    if i < 332 then
      unless x ≥ -1968 && x ≤ 2113 && y ≥ -2127 && y ≤ 1656 do
        throw (IO.userError "Departure outside frame")
      let next := step (word 3) s
      data := data.set! (idx s.cell) ((s.read+1)%5).toUInt8
      s := {next with symbols := symbolAt data}
  IO.println "332 departures and the translated endpoint agree"

end AtlasFive

def main (args : List String) : IO Unit := AtlasFive.verify args
