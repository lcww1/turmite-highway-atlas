import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x709 215 0xe00f01000000100200000000100200300000000000000000000100000000000000100200300000100200000000100000000100200000000100000000000100000100000100200300000100000100000100000000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 8669
#last_grid gridRef15x709 runRef15x709

namespace Ref15x709
def rule := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 160, 162, 164, 166, 170, 172, 174, 175, 176, 178, 179, 182, 183, 185, 186, 189, 193, 194, 195, 196, 198, 199, 200, 201, 202, 203, 207, 208, 211]
def split : Second.Split 13 := ⟨6,9,4,4,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01000000100200000000100200300000000000000000000100000000000000100200300000100200000000100000000100200000000100000000000100000100000100200300000100000100000100000000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 160, 162, 164, 166, 170, 172, 174, 175, 176, 178, 179, 182, 183, 185, 186, 189, 193, 194, 195, 196, 198, 199, 200, 201, 202, 203, 207, 208, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 160, 162, 164, 166, 170, 172, 174, 175, 176, 178, 179, 182, 183, 185, 186, 189, 193, 194, 195, 196, 198, 199, 200, 201, 202, 203, 207, 208, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 8669 (start 16) gridRef15x709 := runRef15x709

theorem grid : Lift.gate 215 13 16 frame split 63319
    (Carrier.stop 215 schedule gridRef15x709) = true := by decide +kernel

theorem entered : Lift.Entry rule 63319 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,37,40⟩ 214 16 63319
    (Carrier.stop 215 schedule gridRef15x709) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63319 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63319 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 160, 162, 164, 166, 170, 172, 174, 175, 176, 178, 179, 182, 183, 185, 186, 189, 193, 194, 195, 196, 198, 199, 200, 201, 202, 203, 207, 208, 211]

theorem transferred : RawEntry witness split 63319 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63319 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63319 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63319) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63319+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63319) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63319 frame ∧
      Highway (fun i => orbit v (63319+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x709
