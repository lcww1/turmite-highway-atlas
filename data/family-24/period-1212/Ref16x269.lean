import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x269 184 0xf01001101201301400000000000100000100200000000100000000100000000100000100200300400500000000100200300400500600700800000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 5462
#last_grid gridRef16x269 runRef16x269

namespace Ref16x269
def rule := Lift.literal 183 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 154, 155, 161, 163, 164, 166, 167, 169, 170, 173, 175, 176, 177]
def split : Second.Split 14 := ⟨1,4,14,10,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001101201301400000000000100000100200000000100000000100000000100000100200300400500000000100200300400500600700800000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 154, 155, 161, 163, 164, 166, 167, 169, 170, 173, 175, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=183) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 154, 155, 161, 163, 164, 166, 167, 169, 170, 173, 175, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 5462 (start 26) gridRef16x269 := runRef16x269

theorem grid : Lift.gate 184 22 26 frame split 50241
    (Carrier.stop 184 schedule gridRef16x269) = true := by decide +kernel

theorem entered : Lift.Entry rule 50241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-16,44,35⟩ 183 26 50241
    (Carrier.stop 184 schedule gridRef16x269) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50241 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 154, 155, 161, 163, 164, 166, 167, 169, 170, 173, 175, 176, 177]

theorem transferred : RawEntry witness split 50241 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50241 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50241+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50241 frame ∧
      Highway (fun i => orbit v (50241+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x269
