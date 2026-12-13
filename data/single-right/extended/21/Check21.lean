import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 19 := ⟨19,17,15,0,0,0,rfl,rfl,rfl⟩
def target : Frame := ⟨(31,108), .north⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-117)).toNat * 286) + (p.1 - (-134)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -134 || p.1 > 151 || p.2 < -117 || p.2 > 138 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 1124
  let k : Int := ↑(i / 1124)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (2)},{y - k * (2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 286*256 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 1125 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(30,107), .west, symbolAt bytes⟩
  let initialFrame : Frame := ⟨(30,107),.north⟩
  let mut initialCover : List Cell := []
  for i in [0:bytes.size] do
    if bytes[i]!.toNat > 0 then
      initialCover := ((i%286 : Nat) - (134:Int), (i/286 : Nat) - (117:Int)) :: initialCover
  unless state.symbols (31,107) == 16 && state.symbols (34,107) == 17 do
    throw (IO.userError "Wrong initial colours")
  if checkEntry selected.flip initialFrame state initialCover then
    throw (IO.userError "Unexpected entrance at full onset")
  -- This control tests that these are the only two discrepancies.
  let controlTape := put (put state.symbols (31,107) 14) (34,107) 18
  let corrected := {state with symbols := controlTape}
  unless checkEntry selected.flip initialFrame corrected initialCover do
    throw (IO.userError "Further discrepancies")
  IO.println "Two unused corners differ from the first template."
  -- Continue with the original, unmodified state.

  for i in [0:358] do
    if state.cell == (31,107) || state.cell == (34,107) then
      throw (IO.userError "Unexpected corner visit")
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -134 && u ≤ 151 && v ≥ -117 && v ≤ 138 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%21).toUInt8
    state := step (word 19) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 21 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%286 : Nat) + (-134:Int), (i/286 : Nat) + (-117:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 17402677. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:1125] do
    compareRow rows (358+i) state
    state := step (word 19) state
  IO.println "1124 physical events and translated endpoint matched."
