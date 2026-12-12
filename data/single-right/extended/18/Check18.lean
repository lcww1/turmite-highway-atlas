import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def split18 : Split 16 := ⟨16,1,0,0,13,12,rfl,rfl,rfl⟩
def frame18 : Frame := ⟨(242,920), .west⟩
def value18 (data : ByteArray) (p : Cell) : Nat :=
  let x := p.1 + 1053
  let y := p.2 + 861
  if x < 0 || x >= 2010 || y < 0 || y >= 1835 then 0
  else (data[y.toNat * 2010 + x.toNat]!).toNat

def heading18 : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

-- The tape is identically zero outside the rectangle. Include every nonzero
-- entry inside it, without any restriction to a neighbourhood of the head.
def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 2010*1835 do throw (IO.userError "Wrong tape size")
  let rows ← IO.FS.lines trace
  unless rows.size == 957 do throw (IO.userError "Bad trace size")
  let mut cover : List Cell := []
  for i in [0:bytes.size] do
    let c := bytes[i]!.toNat
    unless c < 18 do throw (IO.userError "Illegal colour")
    if c > 0 then cover := ((i%2010 : Nat) - (1053:Int), (i/2010 : Nat) - (861:Int)) :: cover
  let mut state : State := ⟨(242,920), .south, value18 bytes⟩
  IO.println s!"Support size {cover.length}"
  if checkEntry split18 frame18 state cover then throw (IO.userError "Unexpected first entrance")
  let corner := frame18.place (1,0)
  unless state.symbols corner == 15 && (seed split18).symbols (1,0) == 11 do
    throw (IO.userError "Unexpected corner")
  let corrected := {state with symbols := put state.symbols corner 11}
  unless checkEntry split18 frame18 corrected cover do throw (IO.userError "Further discrepancies")
  -- Keep the original state. Advance exactly one block, tracking the complete tape.
  let mut data := bytes
  for i in [0:446] do
    let (x,y) := state.cell
    unless rows[i+1]? == some s!"{i},{x},{y},{heading18 state.heading},{state.read}" do
      throw (IO.userError "First block differs")
    if state.cell == corner then throw (IO.userError "Corner visited")
    let idx := (y+861).toNat * 2010 + (x+1053).toNat
    data := data.set! idx ((state.read+1)%18).toUInt8
    state := step (word 16) state
  let s : State := {state with symbols := value18 data}
  let mut support : List Cell := []
  for i in [0:data.size] do
    if data[i]! > 0 then support := ((i%2010 : Nat) - (1053:Int), (i/2010 : Nat) - (861:Int)) :: support
  let nextFrame : Frame := ⟨(241,921),.west⟩
  IO.println s!"Second support size {support.length}"
  unless checkEntry split18.flip nextFrame s support do throw (IO.userError "No entry")
  let z := nextFrame.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry split18.flip nextFrame control (z :: support) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 4885146906. Control rejected. Blocks {time split18.flip} and {time split18}."
  state := s
  for i in [0:957] do
    let phase := (446+i)%956
    let offset : Int := if 446+i >= 956 then 2 else 0
    let (x,y) := state.cell
    let row := s!"{phase},{x+offset},{y-offset},{heading18 state.heading},{state.read}"
    unless rows[phase+1]? == some row do throw (IO.userError s!"Mismatch at {i}: {row}")
    state := step (word 16) state
  IO.println "956 physical events and translated endpoint matched."

  let balanced : Split 16 := ⟨8,7,6,8,7,6,rfl,rfl,rfl⟩
  let initial := seed balanced
  unless checkEntry balanced ⟨(0,0),.north⟩ initial patch do throw (IO.userError "Bad balanced entrance")
  for p in patch do
    if initial.symbols p != 0 then
      IO.println s!"cell,{p.1},{p.2},{initial.symbols p}"
  let mut b := initial
  for j in [0:478] do
    IO.println s!"event,{j},{b.cell.1},{b.cell.2},{heading18 b.heading},{b.read}"
    b := step (word 16) b
  unless b.cell == (1,1) && b.heading == .west && b.read == initial.read do throw (IO.userError "Balanced endpoint")
