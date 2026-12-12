import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def split17 : Split 15 := ⟨0,13,1,15,0,10,rfl,rfl,rfl⟩
def frame17 : Frame := ⟨(-240,948), .west⟩
def value17 (data : ByteArray) (p : Cell) : Nat :=
  let x := p.1 + 828
  let y := p.2 + 823
  if x < 0 || x >= 1835 || y < 0 || y >= 1827 then 0
  else (data[y.toNat * 1835 + x.toNat]!).toNat

def heading17 : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

-- The tape is identically zero outside the rectangle. Include every nonzero
-- entry inside it, without any restriction to a neighbourhood of the head.
def main (args : List String) : IO Unit := do
  let [file, trace] := args | throw (IO.userError "Expected tape.bin and trace.csv")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == 1835*1827 do throw (IO.userError "Wrong tape size")
  let mut cover : List Cell := []
  for i in [0:bytes.size] do
    let c := bytes[i]!.toNat
    unless c < 17 do throw (IO.userError "Illegal colour")
    if c > 0 then cover := ((i%1835 : Nat) - (828:Int), (i/1835 : Nat) - (823:Int)) :: cover
  let s : State := ⟨(-240,948), .south, value17 bytes⟩
  IO.println s!"Support size {cover.length}"
  unless checkEntry split17 frame17 s cover do throw (IO.userError "No entry")
  let z := frame17.place (100,100)
  let control := {s with symbols := put s.symbols z 1}
  if checkEntry split17 frame17 control (z :: cover) then throw (IO.userError "Obstructed control accepted")
  IO.println s!"Entry matched at 3202367428. Control rejected. Blocks {time split17} and {time split17.flip}."
  let rows ← IO.FS.lines trace
  unless rows.size == 901 do throw (IO.userError "Bad trace size")
  let mut state := s
  for i in [0:901] do
    let phase := (488+i)%900
    let offset : Int := if 488+i >= 900 then 2 else 0
    let (x,y) := state.cell
    let row := s!"{phase},{x+offset},{y-offset},{heading17 state.heading},{state.read}"
    unless rows[phase+1]? == some row do throw (IO.userError s!"Mismatch at {i}: {row}")
    state := step (word 15) state
  IO.println "900 physical events and translated endpoint matched."
