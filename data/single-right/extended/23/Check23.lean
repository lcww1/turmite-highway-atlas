import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 21 := ⟨4,18,13,17,1,4,rfl,rfl,rfl⟩
def target : Frame := ⟨(762,1023), .north⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-1614)).toNat * 3008) + (p.1 - (-1366)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -1366 || p.1 > 1641 || p.2 < -1614 || p.2 > 1505 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 1236
  let k : Int := ↑(i / 1236)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (2)},{y - k * (2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 3008*3120 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 1237 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(765,1022), .east, symbolAt bytes⟩
  -- Begin with the actual complete snapshot at full event onset.
  for i in [0:42] do
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -1366 && u ≤ 1641 && v ≥ -1614 && v ≤ 1505 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%23).toUInt8
    state := step (word 21) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 23 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%3008 : Nat) + (-1366:Int), (i/3008 : Nat) + (-1614:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 21742120711. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:1237] do
    compareRow rows (42+i) state
    state := step (word 21) state
  IO.println "1236 physical events and translated endpoint matched."
