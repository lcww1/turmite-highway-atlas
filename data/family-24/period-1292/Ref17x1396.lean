import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1396 246 0x1001101200000100200300000000000000000100000000000000100000100200000100200300000100200000000000000000100200000100000100000100000100000000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 10044
#last_grid gridRef17x1396 runRef17x1396

namespace Ref17x1396
def rule := Lift.literal 245 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 202, 204, 206, 208, 210, 213, 214, 215, 216, 217, 220, 224, 227, 229, 230, 231, 232, 234, 235, 236, 237, 238, 242]
def split : Second.Split 15 := ⟨6,10,11,6,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-21),.east⟩
def schedule := 0x1001101200000100200300000000000000000100000000000000100000100200000100200300000100200000000000000000100200000100000100000100000100000000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 202, 204, 206, 208, 210, 213, 214, 215, 216, 217, 220, 224, 227, 229, 230, 231, 232, 234, 235, 236, 237, 238, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=245) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 202, 204, 206, 208, 210, 213, 214, 215, 216, 217, 220, 224, 227, 229, 230, 231, 232, 234, 235, 236, 237, 238, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 10044 (start 25) gridRef17x1396 := runRef17x1396

theorem grid : Lift.gate 246 15 25 frame split 90526
    (Carrier.stop 246 schedule gridRef17x1396) = true := by decide +kernel

theorem entered : Lift.Entry rule 90526 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-24,35,45⟩ 245 25 90526
    (Carrier.stop 246 schedule gridRef17x1396) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90526 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90526 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 202, 204, 206, 208, 210, 213, 214, 215, 216, 217, 220, 224, 227, 229, 230, 231, 232, 234, 235, 236, 237, 238, 242]

theorem transferred : RawEntry witness split 90526 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90526 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90526 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=90526) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90526+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=90526) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90526 frame ∧
      Highway (fun i => orbit v (90526+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1396
