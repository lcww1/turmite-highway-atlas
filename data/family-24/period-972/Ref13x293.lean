import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x293 183 0xc00d00e00000000100200300000000000000000000000000100200000000000000100000000000100200300000100000000000100200000100200300000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 6827
#last_grid gridRef13x293 runRef13x293

namespace Ref13x293
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 146, 149, 150, 151, 153, 157, 158, 159, 161, 162, 163, 164, 167, 168, 169, 170, 171, 172, 173, 174, 178, 179]
def split : Second.Split 11 := ⟨2,4,5,6,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00000000100200300000000000000000000000000100200000000000000100000000000100200300000100000000000100200000100200300000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 146, 149, 150, 151, 153, 157, 158, 159, 161, 162, 163, 164, 167, 168, 169, 170, 171, 172, 173, 174, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 146, 149, 150, 151, 153, 157, 158, 159, 161, 162, 163, 164, 167, 168, 169, 170, 171, 172, 173, 174, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 6827 (start 19) gridRef13x293 := runRef13x293

theorem grid : Lift.gate 183 13 19 frame split 44751
    (Carrier.stop 183 schedule gridRef13x293) = true := by decide +kernel

theorem entered : Lift.Entry rule 44751 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,37,33⟩ 182 19 44751
    (Carrier.stop 183 schedule gridRef13x293) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44751 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44751 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 146, 149, 150, 151, 153, 157, 158, 159, 161, 162, 163, 164, 167, 168, 169, 170, 171, 172, 173, 174, 178, 179]

theorem transferred : RawEntry witness split 44751 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44751 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44751 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=44751) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44751+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=44751) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44751 frame ∧
      Highway (fun i => orbit v (44751+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x293
