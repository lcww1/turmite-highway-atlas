import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x723 232 0xe00f01000000100000100000000100200000100000000100200300000000100200300400500600700800000100000000100000100000100000000100200000100000000000100000000100200300000000000000000100000100000100000100200300400500000000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 11136
#last_grid gridRef15x723 runRef15x723

namespace Ref15x723
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 212, 213, 217, 218, 220, 223, 224, 226, 228]
def split : Second.Split 13 := ⟨4,3,9,6,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f01000000100000100000000100200000100000000100200300000000100200300400500600700800000100000000100000100000100000000100200000100000000000100000000100200300000000000000000100000100000100000100200300400500000000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 212, 213, 217, 218, 220, 223, 224, 226, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 212, 213, 217, 218, 220, 223, 224, 226, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 11136 (start 19) gridRef15x723 := runRef15x723

theorem grid : Lift.gate 232 15 19 frame split 73477
    (Carrier.stop 232 schedule gridRef15x723) = true := by decide +kernel

theorem entered : Lift.Entry rule 73477 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,41,37⟩ 231 19 73477
    (Carrier.stop 232 schedule gridRef15x723) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73477 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73477 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 212, 213, 217, 218, 220, 223, 224, 226, 228]

theorem transferred : RawEntry witness split 73477 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73477 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73477 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73477) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73477+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73477) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73477 frame ∧
      Highway (fun i => orbit v (73477+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x723
