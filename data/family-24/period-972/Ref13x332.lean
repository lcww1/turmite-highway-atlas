import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x332 268 0xc00d00e00f01001101201301401501601701801901a01b01c01d00000000000100000100200300400500600700800000100200300000100000000100200000000100200000000100200000100200000100000100000100000100000100200300000000100000000000100000000000100000100200300400500000100200300000100000000100200000000000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 36 "" 16384 14076
#last_grid gridRef13x332 runRef13x332

namespace Ref13x332
def rule := Lift.literal 267 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 192, 194, 195, 196, 198, 199, 200, 202, 203, 207, 209, 211, 213, 215, 218, 221, 222, 225, 226, 229, 230, 232, 236, 245, 247, 248, 249]
def split : Second.Split 11 := ⟨6,2,3,2,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0xc00d00e00f01001101201301401501601701801901a01b01c01d00000000000100000100200300400500600700800000100200300000100000000100200000000100200000000100200000100200000100000100000100000100000100200300000000100000000000100000000000100000100200300400500000100200300000100000000100200000000000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 268 schedule :=
  Lift.checked (k:=267) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 192, 194, 195, 196, 198, 199, 200, 202, 203, 207, 209, 211, 213, 215, 218, 221, 222, 225, 226, 229, 230, 232, 236, 245, 247, 248, 249]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=267) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 192, 194, 195, 196, 198, 199, 200, 202, 203, 207, 209, 211, 213, 215, 218, 221, 222, 225, 226, 229, 230, 232, 236, 245, 247, 248, 249]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 268 schedule 14076 (start 36) gridRef13x332 := runRef13x332

theorem grid : Lift.gate 268 23 36 frame split 123974
    (Carrier.stop 268 schedule gridRef13x332) = true := by decide +kernel

theorem entered : Lift.Entry rule 123974 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-32,-26,52,58⟩ 267 36 123974
    (Carrier.stop 268 schedule gridRef13x332) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 123974 ≤ 267 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 123974 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 255 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 192, 194, 195, 196, 198, 199, 200, 202, 203, 207, 209, 211, 213, 215, 218, 221, 222, 225, 226, 229, 230, 232, 236, 245, 247, 248, 249]

theorem transferred : RawEntry witness split 123974 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 123974 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 123974 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=123974) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (123974+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=123974) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 267 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 123974 frame ∧
      Highway (fun i => orbit v (123974+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=267) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x332
