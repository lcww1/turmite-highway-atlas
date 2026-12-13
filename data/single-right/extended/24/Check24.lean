import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 22 := ⟨0,20,3,22,0,15,rfl,rfl,rfl⟩
def target : Frame := ⟨(-688,-11), .south⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-756)).toNat * 1590) + (p.1 - (-763)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -763 || p.1 > 826 || p.2 < -756 || p.2 > 726 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 1292
  let k : Int := ↑(i / 1292)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (-2)},{y - k * (-2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 1590*1483 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 1293 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(-689,-10), .west, symbolAt bytes⟩
  -- Begin with the actual complete snapshot at full event onset.
  for i in [0:2] do
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -763 && u ≤ 826 && v ≥ -756 && v ≤ 726 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%24).toUInt8
    state := step (word 22) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 24 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%1590 : Nat) + (-763:Int), (i/1590 : Nat) + (-756:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 2722618675. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:1293] do
    compareRow rows (2+i) state
    state := step (word 22) state
  IO.println "1292 physical events and translated endpoint matched."
