import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x445 264 0xd00e00000100200300400000000100000100000100000000100200000100000100200300000000100000000000000100200300000100200000100000000000000000000100000000000100200300400000100000000100000000100000100200000000100200300000000100000100200000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 17464
#last_grid gridRef14x445 runRef14x445

namespace Ref14x445
def rule := Lift.literal 263 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 229, 233, 234, 235, 236, 238, 239, 243, 245, 248, 249, 251, 253, 255, 256, 261]
def split : Second.Split 12 := ⟨3,1,3,6,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xd00e00000100200300400000000100000100000100000000100200000100000100200300000000100000000000000100200300000100200000100000000000000000000100000000000100200300400000100000000100000000100000100200000000100200300000000100000100200000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 264 schedule :=
  Lift.checked (k:=263) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 229, 233, 234, 235, 236, 238, 239, 243, 245, 248, 249, 251, 253, 255, 256, 261]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=263) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 229, 233, 234, 235, 236, 238, 239, 243, 245, 248, 249, 251, 253, 255, 256, 261]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 264 schedule 17464 (start 23) gridRef14x445 := runRef14x445

theorem grid : Lift.gate 264 34 23 frame split 148972
    (Carrier.stop 264 schedule gridRef14x445) = true := by decide +kernel

theorem entered : Lift.Entry rule 148972 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-30,54,67⟩ 263 23 148972
    (Carrier.stop 264 schedule gridRef14x445) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 148972 ≤ 263 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 148972 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 261 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 229, 233, 234, 235, 236, 238, 239, 243, 245, 248, 249, 251, 253, 255, 256, 261]

theorem transferred : RawEntry witness split 148972 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 148972 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 148972 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=148972) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (148972+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=148972) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 263 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 148972 frame ∧
      Highway (fun i => orbit v (148972+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=263) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x445
