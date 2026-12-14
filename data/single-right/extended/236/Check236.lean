import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 234 := ⟨0,0,229,234,232,1,rfl,rfl,rfl⟩
def target : Frame := ⟨(-352,-425), .south⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-575)).toNat * 950) + (p.1 - (-494)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -494 || p.1 > 455 || p.2 < -575 || p.2 > 523 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 13164
  let k : Int := ↑(i / 13164)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (-2)},{y - k * (-2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 950*1099 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 13165 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(-353,-424), .west, symbolAt bytes⟩
  -- Begin with the actual complete snapshot at full event onset.
  for i in [0:2] do
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -494 && u ≤ 455 && v ≥ -575 && v ≤ 523 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%236).toUInt8
    state := step (word 234) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 236 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%950 : Nat) + (-494:Int), (i/950 : Nat) + (-575:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 8718578023. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:13165] do
    compareRow rows (2+i) state
    state := step (word 234) state
  IO.println "13164 physical events and translated endpoint matched."
