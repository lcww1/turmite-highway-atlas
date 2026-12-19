import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x315 235 0xc00000000100000100000100200000000100200000000000100000000100200300400000100200300400000000000100000100000000000000100200000100000000000000100200300000000000100000100200300400500600000000000100200000000100200300000100200300000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 14402
#last_grid gridRef13x315 runRef13x315

namespace Ref13x315
def rule := Lift.literal 234 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 190, 191, 192, 194, 197, 198, 199, 200, 202, 204, 205, 206, 211, 216, 217, 219, 220, 221, 224, 225, 228, 230, 232, 233]
def split : Second.Split 11 := ⟨2,6,3,6,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000000100000100000100200000000100200000000000100000000100200300400000100200300400000000000100000100000000000000100200000100000000000000100200300000000000100000100200300400500600000000000100200000000100200300000100200300000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 190, 191, 192, 194, 197, 198, 199, 200, 202, 204, 205, 206, 211, 216, 217, 219, 220, 221, 224, 225, 228, 230, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 190, 191, 192, 194, 197, 198, 199, 200, 202, 204, 205, 206, 211, 216, 217, 219, 220, 221, 224, 225, 228, 230, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 14402 (start 28) gridRef13x315 := runRef13x315

theorem grid : Lift.gate 235 22 28 frame split 111342
    (Carrier.stop 235 schedule gridRef13x315) = true := by decide +kernel

theorem entered : Lift.Entry rule 111342 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-33,46,56⟩ 234 28 111342
    (Carrier.stop 235 schedule gridRef13x315) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111342 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111342 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 190, 191, 192, 194, 197, 198, 199, 200, 202, 204, 205, 206, 211, 216, 217, 219, 220, 221, 224, 225, 228, 230, 232, 233]

theorem transferred : RawEntry witness split 111342 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111342 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111342 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=111342) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111342+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=111342) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111342 frame ∧
      Highway (fun i => orbit v (111342+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x315
