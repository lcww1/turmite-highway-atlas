import Parts.Five0000
import Parts.Five0002
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open Lean Elab Command in
run_cmd do
  let info ← getConstInfo ``fivePart2
  liftCoreM <| addDecl (.thmDecl {name := `fivePart1, levelParams := [], type := info.type, value := mkConst ``fivePart2})
#join_quick skipOne fivePart 2 1984
