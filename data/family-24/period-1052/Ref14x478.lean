import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x478 238 0xd00e00000100000100000100200300400000000000000000000000000000000000000000100200300000000000100000100000000000000000100200000100000000100200300000000000100200000000100200300400000000000100000100200300000000100000100200300000100200000100200300400000100000100000000000000100200300400000000100000100000000000000100200000000100000100200000000100000000100000100000000000000100000000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 21041
#last_grid gridRef14x478 runRef14x478

namespace Ref14x478
def rule := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 114, 116, 117, 118, 119, 121, 123, 124, 126, 127, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 149, 150, 151, 152, 154, 156, 161, 164, 168, 170, 171, 175, 177, 178, 179, 184, 185, 188, 189, 190, 194, 195, 197, 200, 201, 202, 203, 204, 206, 208, 209, 210, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 231, 233, 235]
def split : Second.Split 12 := ⟨3,3,10,6,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(44,-18),.east⟩
def schedule := 0xd00e00000100000100000100200300400000000000000000000000000000000000000000100200300000000000100000100000000000000000100200000100000000100200300000000000100200000000100200300400000000000100000100200300000000100000100200300000100200000100200300400000100000100000000000000100200300400000000100000100000000000000100200000000100000100200000000100000000100000100000000000000100000000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 114, 116, 117, 118, 119, 121, 123, 124, 126, 127, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 149, 150, 151, 152, 154, 156, 161, 164, 168, 170, 171, 175, 177, 178, 179, 184, 185, 188, 189, 190, 194, 195, 197, 200, 201, 202, 203, 204, 206, 208, 209, 210, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 231, 233, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 114, 116, 117, 118, 119, 121, 123, 124, 126, 127, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 149, 150, 151, 152, 154, 156, 161, 164, 168, 170, 171, 175, 177, 178, 179, 184, 185, 188, 189, 190, 194, 195, 197, 200, 201, 202, 203, 204, 206, 208, 209, 210, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 231, 233, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 21041 (start 23) gridRef14x478 := runRef14x478

theorem grid : Lift.gate 238 26 23 frame split 144232
    (Carrier.stop 238 schedule gridRef14x478) = true := by decide +kernel

theorem entered : Lift.Entry rule 144232 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-32,65,46⟩ 237 23 144232
    (Carrier.stop 238 schedule gridRef14x478) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 144232 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 144232 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 114, 116, 117, 118, 119, 121, 123, 124, 126, 127, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 149, 150, 151, 152, 154, 156, 161, 164, 168, 170, 171, 175, 177, 178, 179, 184, 185, 188, 189, 190, 194, 195, 197, 200, 201, 202, 203, 204, 206, 208, 209, 210, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 231, 233, 235]

theorem transferred : RawEntry witness split 144232 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 144232 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 144232 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=144232) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (144232+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=144232) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 144232 frame ∧
      Highway (fun i => orbit v (144232+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x478
