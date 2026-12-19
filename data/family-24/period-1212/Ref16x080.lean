import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x080 207 0xf00000100000100200000000100200300000000000100200000100000000000100200000100000100200000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 9855
#last_grid gridRef16x080 runRef16x080

namespace Ref16x080
def rule := Lift.literal 206 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 183, 186, 187, 188, 190, 193, 194, 195, 199, 200, 203, 205]
def split : Second.Split 14 := ⟨0,5,5,11,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100000100200000000100200300000000000100200000100000000000100200000100000100200000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 183, 186, 187, 188, 190, 193, 194, 195, 199, 200, 203, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=206) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 183, 186, 187, 188, 190, 193, 194, 195, 199, 200, 203, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 9855 (start 19) gridRef16x080 := runRef16x080

theorem grid : Lift.gate 207 33 19 frame split 84896
    (Carrier.stop 207 schedule gridRef16x080) = true := by decide +kernel

theorem entered : Lift.Entry rule 84896 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,39,54⟩ 206 19 84896
    (Carrier.stop 207 schedule gridRef16x080) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84896 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84896 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 183, 186, 187, 188, 190, 193, 194, 195, 199, 200, 203, 205]

theorem transferred : RawEntry witness split 84896 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84896 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84896 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84896) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84896+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84896) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84896 frame ∧
      Highway (fun i => orbit v (84896+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x080
