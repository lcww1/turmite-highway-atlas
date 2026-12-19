import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x282 231 0xc00d00000100200300000100000100200300400500000000000000000100000100200300000000000100200000000000000100000000100200300400500000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 12800
#last_grid gridRef13x282 runRef13x282

namespace Ref13x282
def rule := Lift.literal 230 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 198, 199, 200, 201, 204, 205, 206, 210, 212, 213, 214, 215, 216, 222, 224, 228]
def split : Second.Split 11 := ⟨2,3,6,6,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00d00000100200300000100000100200300400500000000000000000100000100200300000000000100200000000000000100000000100200300400500000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 198, 199, 200, 201, 204, 205, 206, 210, 212, 213, 214, 215, 216, 222, 224, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=230) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 198, 199, 200, 201, 204, 205, 206, 210, 212, 213, 214, 215, 216, 222, 224, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 12800 (start 27) gridRef13x282 := runRef13x282

theorem grid : Lift.gate 231 13 27 frame split 68965
    (Carrier.stop 231 schedule gridRef13x282) = true := by decide +kernel

theorem entered : Lift.Entry rule 68965 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-21,48,35⟩ 230 27 68965
    (Carrier.stop 231 schedule gridRef13x282) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68965 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68965 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 198, 199, 200, 201, 204, 205, 206, 210, 212, 213, 214, 215, 216, 222, 224, 228]

theorem transferred : RawEntry witness split 68965 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68965 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68965 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68965) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68965+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68965) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68965 frame ∧
      Highway (fun i => orbit v (68965+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x282
