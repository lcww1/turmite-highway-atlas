import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x224 254 0xf01001101201301401501601701801900000000000000100000100200300000000100200000100200300400000000100200300400000000100200000000100200000100000100200300400500600700800000000000100200000100000100200300400500600700800900a00b00000100200000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 18980
#last_grid gridRef16x224 runRef16x224

namespace Ref16x224
def rule := Lift.literal 253 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 192, 194, 197, 198, 199, 208, 210, 213, 214, 217, 218, 223, 224, 229, 232, 233, 237, 239, 240, 241, 242]
def split : Second.Split 14 := ⟨1,1,14,10,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-3),.east⟩
def schedule := 0xf01001101201301401501601701801900000000000000100000100200300000000100200000100200300400000000100200300400000000100200000000100200000100000100200300400500600700800000000000100200000100000100200300400500600700800900a00b00000100200000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 254 schedule :=
  Lift.checked (k:=253) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 192, 194, 197, 198, 199, 208, 210, 213, 214, 217, 218, 223, 224, 229, 232, 233, 237, 239, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=253) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 192, 194, 197, 198, 199, 208, 210, 213, 214, 217, 218, 223, 224, 229, 232, 233, 237, 239, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 254 schedule 18980 (start 26) gridRef16x224 := runRef16x224

theorem grid : Lift.gate 254 40 26 frame split 138102
    (Carrier.stop 254 schedule gridRef16x224) = true := by decide +kernel

theorem entered : Lift.Entry rule 138102 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-31,49,59⟩ 253 26 138102
    (Carrier.stop 254 schedule gridRef16x224) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 138102 ≤ 253 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 138102 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 180, 192, 194, 197, 198, 199, 208, 210, 213, 214, 217, 218, 223, 224, 229, 232, 233, 237, 239, 240, 241, 242]

theorem transferred : RawEntry witness split 138102 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 138102 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 138102 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=138102) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (138102+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=138102) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 253 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 138102 frame ∧
      Highway (fun i => orbit v (138102+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=253) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x224
