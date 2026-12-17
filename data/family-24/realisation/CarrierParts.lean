import TurmiteLean.CarrierMachine

/-!
Literal-colour adaptation of FiveParts and QuickChunks (TurmiteLean 56b2de76).
A checkpoint row is either a numeral or a prior row XOR a shifted
numeral. Internal patches change the syntax but the kernel still checks
the entire grid. All segment boundaries use full numerals.
-/
namespace TurmiteLean.Highways.SingleRight.KernelMachine.Carrier
open Lean Elab Command

private structure Packed where
  value : Nat
  expr : Expr
  depth : Nat

private abbrev Bank := Std.HashMap Int Packed

private def present (v : Nat) (old : Option Packed) (final : Bool) : Packed := Id.run do
  let raw : Packed := ⟨v, mkRawNatLit v, 0⟩
  if final then return raw
  let some p := old | return raw
  if p.value == v then return p
  if p.depth >= 96 || v.log2 < 1000 then return raw
  let d := v ^^^ p.value
  let lo := (d &&& (d-1)) ^^^ d
  let k := lo.log2
  let delta := d >>> k
  if delta.log2 + 1000 > v.log2 then return raw
  let patch := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit delta) (mkRawNatLit k)
  return ⟨v, mkApp2 (mkConst ``Nat.xor) p.expr patch, p.depth+1⟩

private def gridExpr (s : Grid) (bank : Bank) (final : Bool) : Expr × Bank := Id.run do
  let pack (k : Int) (v : Nat) := present v bank[k]? final
  let lo := pack s.y s.low
  let hi := pack (s.y+1) s.high
  let mut fresh : Bank := ({} : Bank).insert s.y lo
  fresh := fresh.insert (s.y+1) hi
  let mut stacks := []
  let cons := mkConst ``List.cons [.zero]
  let nat := mkConst ``Nat
  for (stack,offset,step) in [(s.below,-1,-1),(s.above,2,1)] do
    let mut i := s.y + offset + (stack.length : Int)*step
    let mut rows := mkApp (mkConst ``List.nil [.zero]) nat
    for r in stack.reverse do
      i := i-step
      let item := pack i r
      fresh := fresh.insert i item
      rows := mkApp3 cons nat item.expr rows
    stacks := rows :: stacks
  let h := match s.h with
    | .north => ``Side.north
    | .south => ``Side.south
    | .east => ``Side.east
    | .west => ``Side.west
  let y := match s.y with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let grid := mkAppN (mkConst ``Grid.mk) #[mkRawNatLit s.x, y, mkConst h, lo.expr,hi.expr,stacks[1]!,stacks[0]!, mkRawNatLit s.clock, toExpr s.ok]

  return (grid,fresh)

private def register (name : Name) (m t n : Nat) (a b : Expr) (pf : Option Expr := none) :
    CoreM Unit := do
  let goal := mkApp5 (mkConst ``Chain) (mkRawNatLit m) (mkRawNatLit t) (mkRawNatLit n) a b
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Grid) b
  let proof := pf.getD (mkAppN (mkConst ``Chain.part) #[mkRawNatLit m,mkRawNatLit t,mkRawNatLit n,a,b,refl,yes])
  addDecl (.thmDecl { name := name, levelParams := [], type := goal, value := proof })

private def proveSegment (name : Name) (m t chunk n : Nat) (s : Grid) : CoreM Unit := do
  unless 0 < n && chunk > 0 do throwError "empty block"
  let mut z := s
  let (initial,initialBank) := gridExpr z {} true
  let mut bank := initialBank
  let mut a := initial
  let mut last := name
  let mut i := 0
  for _ in [:((n+chunk-1)/chunk)] do
    let size := min chunk (n-i)
    z := propose m t size z
    unless z.ok do throwError "column guard at {i+size}"
    let (b,nextBank) := gridExpr z bank (i+size==n)
    bank := nextBank
    -- Internal helpers keep large transient states out of Lean's library
    -- suggestion index. Each declaration still goes through addDecl.
    let label := if i == 0 && size == n then name else name ++ Name.mkSimple s!"_block{i}"
    register label m t size a b
    if i > 0 then
      let joint := if i+size == n then name else name ++ Name.mkSimple s!"_upto{i+size}"
      let proof := mkAppN (mkConst ``Chain.join) #[mkRawNatLit m,mkRawNatLit t,mkRawNatLit i,mkRawNatLit size,
        initial,a,b,mkConst last,mkConst label]
      register joint m t (i+size) initial b (some proof)
      last := joint
    else last := label
    a := b
    i := i+size
    if i % 131072 == 0 then IO.eprintln s!"{name}: {i} of {n} right turns"

/-- Each prefixed segment reads an untrusted proposal. The preceding
segment must prove the complete state at exactly this boundary. -/
private def proposal (path : String) : IO Grid := do
  let ls := (← IO.FS.readFile path).splitOn "\n"
  let [x,y,h,t,n,b] := (ls.headD "").splitOn " " | throw (IO.userError "bad header")
  let face := match h with
    | "0" => Side.north
    | "1" => Side.east
    | "2" => Side.south
    | _ => Side.west
  let rows := (ls.drop 1 |>.take n.toNat!).map fun line =>
    (line.splitOn " ").foldl (fun r w => (r <<< 60) + w.toNat!) 0
  let [lo,hi] := (rows.drop b.toNat!).take 2 | throw (IO.userError "missing focus")
  return ⟨x.toNat!,y.toInt!,face,lo,hi,(rows.take b.toNat!).reverse,rows.drop (b.toNat!+2),
          t.toNat!,true⟩

elab "#carrier_part " id:ident m:num t:num x:num path:str chunk:num n:num : command => do
  let s ← if path.getString == "" then pure (start x.getNat) else liftM (proposal path.getString)
  liftCoreM <| proveSegment id.getId m.getNat t.getNat chunk.getNat n.getNat s


end TurmiteLean.Highways.SingleRight.KernelMachine.Carrier
