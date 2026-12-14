import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 26 := ⟨24,23,0,2,1,22,rfl,rfl,rfl⟩
def target : Frame := ⟨(572,742), .west⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-916)).toNat * 1926) + (p.1 - (-937)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -937 || p.1 > 988 || p.2 < -916 || p.2 > 897 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 1516
  let k : Int := ↑(i / 1516)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (-2)},{y - k * (2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 1926*1814 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 1517 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(573,745), .north, symbolAt bytes⟩
  -- Begin with the actual complete snapshot at full event onset.
  for i in [0:186] do
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -937 && u ≤ 988 && v ≥ -916 && v ≤ 897 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%28).toUInt8
    state := step (word 26) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 28 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%1926 : Nat) + (-937:Int), (i/1926 : Nat) + (-916:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 5518395212. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:1517] do
    compareRow rows (186+i) state
    state := step (word 26) state
  IO.println "1516 physical events and translated endpoint matched."
