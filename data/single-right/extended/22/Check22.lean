import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def selected : Split 20 := ⟨20,18,4,0,0,12,rfl,rfl,rfl⟩
def target : Frame := ⟨(-183,-1308), .south⟩
def idx (p : Cell) : Nat :=
  ((p.2 - (-1416)).toNat * 2351) + (p.1 - (-1139)).toNat

def symbolAt (data : ByteArray) (p : Cell) : Nat :=
  if p.1 < -1139 || p.1 > 1211 || p.2 < -1416 || p.2 > 1172 then 0
  else (data[idx p]!).toNat

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareRow (rows : Array String) (i : Nat) (s : State) : IO Unit := do
  let j := i % 1180
  let k : Int := ↑(i / 1180)
  let (x,y) := s.cell
  let row := s!"{j},{x - k * (-2)},{y - k * (-2)},{code s.heading},{s.read}"
  unless rows[j+1]? == some row do throw (IO.userError s!"Mismatch at {i} with {row}")

def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 2351*2589 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 1181 do throw (IO.userError "Bad trace size")
  let mut data := bytes
  let mut state : State := ⟨(-182,-1311), .west, symbolAt bytes⟩
  -- Begin with the actual complete snapshot at full event onset.
  for i in [0:358] do
    compareRow rows i state
    let (u,v) := state.cell
    unless u ≥ -1139 && u ≤ 1211 && v ≥ -1416 && v ≤ 1172 do
      throw (IO.userError "Departure outside the recorded rectangle")
    data := data.set! (idx state.cell) ((state.read+1)%22).toUInt8
    state := step (word 20) state
  let s : State := {state with symbols := symbolAt data}
  let mut cover : List Cell := []
  for i in [0:data.size] do
    let val := data[i]!.toNat
    unless val < 22 do throw (IO.userError "Bad colour")
    if val > 0 then cover := ((i%2351 : Nat) + (-1139:Int), (i/2351 : Nat) + (-1416:Int)) :: cover
  IO.println s!"Support size {cover.length}"
  unless checkEntry selected target s cover do throw (IO.userError "No entry")
  let z := target.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry selected target control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 10345805061. Control rejected. Blocks {time selected} and {time selected.flip}."
  state := s
  for i in [0:1181] do
    compareRow rows (358+i) state
    state := step (word 20) state
  IO.println "1180 physical events and translated endpoint matched."
