import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x344 260 0xc00d00e00f00000000000000000100000000000000100000000100200300000100200000000100000100000000000000100000100000100200000000100200300000100200300000000000100200000000000000000100200300000100200000100000100200300400000100000100000100200000100000100200000000000100000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 34 "" 16384 16414
#last_grid gridRef13x344 runRef13x344

namespace Ref13x344
def rule := Lift.literal 259 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 210, 211, 212, 216, 220, 221, 224, 226, 228, 229, 230, 231, 233, 235, 236, 239, 243, 244, 246, 247, 248, 249, 251, 252, 253, 254, 255]
def split : Second.Split 11 := ⟨6,1,3,2,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0xc00d00e00f00000000000000000100000000000000100000000100200300000100200000000100000100000000000000100000100000100200000000100200300000100200300000000000100200000000000000000100200300000100200000100000100200300400000100000100000100200000100000100200000000000100000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 260 schedule :=
  Lift.checked (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 210, 211, 212, 216, 220, 221, 224, 226, 228, 229, 230, 231, 233, 235, 236, 239, 243, 244, 246, 247, 248, 249, 251, 252, 253, 254, 255]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 210, 211, 212, 216, 220, 221, 224, 226, 228, 229, 230, 231, 233, 235, 236, 239, 243, 244, 246, 247, 248, 249, 251, 252, 253, 254, 255]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 260 schedule 16414 (start 34) gridRef13x344 := runRef13x344

theorem grid : Lift.gate 260 24 34 frame split 134938
    (Carrier.stop 260 schedule gridRef13x344) = true := by decide +kernel

theorem entered : Lift.Entry rule 134938 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-27,52,55⟩ 259 34 134938
    (Carrier.stop 260 schedule gridRef13x344) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 134938 ≤ 259 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 134938 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 255 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 210, 211, 212, 216, 220, 221, 224, 226, 228, 229, 230, 231, 233, 235, 236, 239, 243, 244, 246, 247, 248, 249, 251, 252, 253, 254, 255]

theorem transferred : RawEntry witness split 134938 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 134938 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 134938 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=134938) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (134938+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=134938) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 259 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 134938 frame ∧
      Highway (fun i => orbit v (134938+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=259) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x344
