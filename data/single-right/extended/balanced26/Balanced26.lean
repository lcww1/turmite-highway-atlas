import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def code : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def main : IO Unit := do
  let d : Split 24 := ⟨12,11,10,12,11,10,rfl,rfl,rfl⟩
  let initial := seed d
  unless checkEntry d ⟨(0,0),.north⟩ initial patch do throw (IO.userError "No entry")
  unless time d == 702 do throw (IO.userError "Incorrect duration")
  for p in patch do
    if initial.symbols p != 0 then
      IO.println s!"cell,{p.1},{p.2},{initial.symbols p}"
  let mut b := initial
  for j in [0:702] do
    IO.println s!"event,{j},{b.cell.1},{b.cell.2},{code b.heading},{b.read}"
    b := step (word 24) b
  unless b.cell == (1,1) && b.heading == .west && b.read == initial.read do throw (IO.userError "Balanced endpoint")
