import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x390 240 0xc00d00e00f01000000000100200300000000100000000000100000100000000100200000100200300000100000100000000100200000100000000000100000000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 17364
#last_grid gridRef13x390 runRef13x390

namespace Ref13x390
def rule := Lift.literal 239 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 202, 204, 207, 208, 210, 212, 216, 219, 220, 222, 224, 225, 226, 228, 229, 233, 234]
def split : Second.Split 11 := ⟨3,2,6,5,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xc00d00e00f01000000000100200300000000100000000000100000100000000100200000100200300000100000100000000100200000100000000000100000000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 202, 204, 207, 208, 210, 212, 216, 219, 220, 222, 224, 225, 226, 228, 229, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 202, 204, 207, 208, 210, 212, 216, 219, 220, 222, 224, 225, 226, 228, 229, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 17364 (start 20) gridRef13x390 := runRef13x390

theorem grid : Lift.gate 240 13 20 frame split 87809
    (Carrier.stop 240 schedule gridRef13x390) = true := by decide +kernel

theorem entered : Lift.Entry rule 87809 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-23,40,45⟩ 239 20 87809
    (Carrier.stop 240 schedule gridRef13x390) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87809 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87809 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 202, 204, 207, 208, 210, 212, 216, 219, 220, 222, 224, 225, 226, 228, 229, 233, 234]

theorem transferred : RawEntry witness split 87809 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87809 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87809 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=87809) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87809+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=87809) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87809 frame ∧
      Highway (fun i => orbit v (87809+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x390
