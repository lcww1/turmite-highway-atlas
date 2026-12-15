import TurmiteLean.Geometry

open TurmiteLean.Highways.SingleRight
open Second.Atlas

def bits (x : Flags) : String :=
  String.ofList ([x.1,x.2.1,x.2.2].map fun b => if b then '1' else '0')

def main : IO Unit := do
  for (a,b) in cases33 do
    let w := encode (pattern a) ++ encode (pattern b)
    let t := String.ofList (w.map fun r => if r then 'R' else 'L')
    IO.println (bits a ++ bits b ++ "," ++ t)
