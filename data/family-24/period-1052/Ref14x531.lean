import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x531 240 0xd00e00f01001101201301401501600000100200300400500600700800900a00b00c00d00000000100200000000000100200000000100200000000000100200000100000000100200300400000000000100000000000000100200300000100000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 33 "" 16384 14073
#last_grid gridRef14x531 runRef14x531

namespace Ref14x531
def rule := Lift.literal 239 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 178, 182, 183, 184, 185, 187, 188, 189, 194, 195, 197, 200, 201, 202, 205, 206, 209, 210, 211, 214, 215, 229]
def split : Second.Split 12 := ⟨6,3,1,3,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xd00e00f01001101201301401501600000100200300400500600700800900a00b00c00d00000000100200000000000100200000000100200000000000100200000100000000100200300400000000000100000000000000100200300000100000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 178, 182, 183, 184, 185, 187, 188, 189, 194, 195, 197, 200, 201, 202, 205, 206, 209, 210, 211, 214, 215, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=239) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 178, 182, 183, 184, 185, 187, 188, 189, 194, 195, 197, 200, 201, 202, 205, 206, 209, 210, 211, 214, 215, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 14073 (start 33) gridRef14x531 := runRef14x531

theorem grid : Lift.gate 240 28 33 frame split 108248
    (Carrier.stop 240 schedule gridRef14x531) = true := by decide +kernel

theorem entered : Lift.Entry rule 108248 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-22,53,43⟩ 239 33 108248
    (Carrier.stop 240 schedule gridRef14x531) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 108248 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 108248 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 178, 182, 183, 184, 185, 187, 188, 189, 194, 195, 197, 200, 201, 202, 205, 206, 209, 210, 211, 214, 215]

theorem transferred : RawEntry witness split 108248 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 108248 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 108248 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=108248) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (108248+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=108248) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 108248 frame ∧
      Highway (fun i => orbit v (108248+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x531
