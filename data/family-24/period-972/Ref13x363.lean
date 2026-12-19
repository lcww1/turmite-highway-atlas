import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x363 225 0xc00d00000100000000000000000100000000000000100000100200000100200000000100000000100200000000000100000100000000100000100000100000000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 36 "" 16384 13392
#last_grid gridRef13x363 runRef13x363

namespace Ref13x363
def rule := Lift.literal 224 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 196, 199, 200, 202, 203, 206, 209, 211, 212, 213, 214, 216, 217, 218, 219, 220, 222]
def split : Second.Split 11 := ⟨3,0,3,5,9,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000100000000000000000100000000000000100000100200000100200000000100000000100200000000000100000100000000100000100000100000000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 196, 199, 200, 202, 203, 206, 209, 211, 212, 213, 214, 216, 217, 218, 219, 220, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 196, 199, 200, 202, 203, 206, 209, 211, 212, 213, 214, 216, 217, 218, 219, 220, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 13392 (start 36) gridRef13x363 := runRef13x363

theorem grid : Lift.gate 225 16 36 frame split 104754
    (Carrier.stop 225 schedule gridRef13x363) = true := by decide +kernel

theorem entered : Lift.Entry rule 104754 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-32,-27,50,50⟩ 224 36 104754
    (Carrier.stop 225 schedule gridRef13x363) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104754 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104754 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 196, 199, 200, 202, 203, 206, 209, 211, 212, 213, 214, 216, 217, 218, 219, 220, 222]

theorem transferred : RawEntry witness split 104754 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104754 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104754 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=104754) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104754+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=104754) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104754 frame ∧
      Highway (fun i => orbit v (104754+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x363
