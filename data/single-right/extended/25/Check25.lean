import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 23 := ⟨0,0,18,23,21,1,rfl,rfl,rfl⟩
def target : Frame := ⟨(1165,-221), .east⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-1175)).toNat * 2270) + (p.1 - (-1060)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -1060 || p.1 > 1209 || p.2 < -1175 || p.2 > 1155 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 1348
  let k : Int := ↑(i / 1348)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (2)},{y - k * (-2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 2270*2331 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 1349 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(1164,-222), .south, symbolAt bytes⟩
  -- Begin with the actual complete snapshot at full event onset.
  for i in [0:2] do
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -1060 && u ≤ 1209 && v ≥ -1175 && v ≤ 1155 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%25).toUInt8
    state := step (word 23) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 25 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%2270 : Nat) + (-1060:Int), (i/2270 : Nat) + (-1175:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 9982407734. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:1349] do
    compareRow rows (2+i) state
    state := step (word 23) state
  IO.println "1348 physical events and translated endpoint matched."
