import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x330 230 0xc00d00000100000000000100000100200000000100200000000100200000000000000000100000100200300000100200000100200300400500600700000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 10948
#last_grid gridRef13x330 runRef13x330

namespace Ref13x330
def rule := Lift.literal 229 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 197, 200, 204, 206, 207, 208, 209, 210, 213, 214, 217, 218, 221, 223, 224, 225, 227]
def split : Second.Split 11 := ⟨2,7,6,6,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00d00000100000000000100000100200000000100200000000100200000000000000000100000100200300000100200000100200300400500600700000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 197, 200, 204, 206, 207, 208, 209, 210, 213, 214, 217, 218, 221, 223, 224, 225, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=229) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 197, 200, 204, 206, 207, 208, 209, 210, 213, 214, 217, 218, 221, 223, 224, 225, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 10948 (start 23) gridRef13x330 := runRef13x330

theorem grid : Lift.gate 230 13 23 frame split 60785
    (Carrier.stop 230 schedule gridRef13x330) = true := by decide +kernel

theorem entered : Lift.Entry rule 60785 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,44,32⟩ 229 23 60785
    (Carrier.stop 230 schedule gridRef13x330) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60785 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60785 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 197, 200, 204, 206, 207, 208, 209, 210, 213, 214, 217, 218, 221, 223, 224, 225, 227]

theorem transferred : RawEntry witness split 60785 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60785 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60785 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=60785) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60785+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=60785) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60785 frame ∧
      Highway (fun i => orbit v (60785+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x330
