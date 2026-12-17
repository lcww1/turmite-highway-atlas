import TurmiteLean.CarrierParts
import TurmiteLean.CarrierLift

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Carrier
open Lean Elab Command

-- Expose the last grid as data, without assuming that it is reachable.
elab "#last_grid " id:ident last:ident : command => do
  let info ← getConstInfo last.getId
  unless info.type.isAppOfArity ``Chain 5 do throwError "expected a replay segment"
  liftCoreM <| addDecl (.defnDecl { name := id.getId, type := mkConst ``Grid, value := info.type.appArg!, levelParams := [], hints := .abbrev, safety := .safe })

-- The kernel checks all five arguments, including both grid expressions.
-- A later theorem specialises the left endpoint to the literal blank.
elab "#join_carrier " id:ident stem:ident count:num : command => do
  let n := count.getNat
  unless 0 < n do throwError "empty chain"
  let part (i : Nat) := Name.mkSimple (stem.getId.toString ++ toString i)
  liftCoreM do
    let args (i : Nat) := do
      let inf ← getConstInfo (part i)
      unless inf.type.isAppOfArity ``Chain 5 do throwError "expected a chain"
      return inf.type.getAppArgs
    let a ← args 0
    let mut len := a[2]!.rawNatLit?.get!
    let mut last := part 0
    let mut grid := a[4]!
    for i in [1:n] do
      let b ← args i
      let lbl := if i+1 == n then id.getId else id.getId ++ Name.mkSimple s!"_joined{i}"
      let pf := mkAppN (mkConst ``Chain.join) #[a[0]!,a[1]!,mkRawNatLit len,b[2]!,
        a[3]!,grid,b[4]!,mkConst last,mkConst (part i)]
      len := len + b[2]!.rawNatLit?.get!
      grid := b[4]!
      let goal := mkApp5 (mkConst ``Chain) a[0]! a[1]! (mkRawNatLit len) a[3]! grid
      addDecl (.thmDecl {name := lbl, levelParams := [],type := goal,value := pf})
      last := lbl
end TurmiteLean.Highways.SingleRight.KernelMachine.Carrier
