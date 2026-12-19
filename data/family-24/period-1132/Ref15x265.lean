import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x265 231 0xe00f01001100000000000000100200300000000000100000100200000100000000000000100200300400500600000000000000000100000000100200300400500600000000000000100200000100200300000000100000100000100000100200300400500000000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10255
#last_grid gridRef15x265 runRef15x265

namespace Ref15x265
def rule := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 180, 183, 184, 185, 186, 193, 194, 196, 197, 198, 199, 200, 207, 208, 209, 210, 212, 215, 217, 218, 219, 223, 224, 225, 226]
def split : Second.Split 13 := ⟨1,6,13,9,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xe00f01001100000000000000100200300000000000100000100200000100000000000000100200300400500600000000000000000100000000100200300400500600000000000000100200000100200300000000100000100000100000100200300400500000000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 180, 183, 184, 185, 186, 193, 194, 196, 197, 198, 199, 200, 207, 208, 209, 210, 212, 215, 217, 218, 219, 223, 224, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 180, 183, 184, 185, 186, 193, 194, 196, 197, 198, 199, 200, 207, 208, 209, 210, 212, 215, 217, 218, 219, 223, 224, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 10255 (start 17) gridRef15x265 := runRef15x265

theorem grid : Lift.gate 231 14 17 frame split 64627
    (Carrier.stop 231 schedule gridRef15x265) = true := by decide +kernel

theorem entered : Lift.Entry rule 64627 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,36,36⟩ 230 17 64627
    (Carrier.stop 231 schedule gridRef15x265) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64627 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64627 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 180, 183, 184, 185, 186, 193, 194, 196, 197, 198, 199, 200, 207, 208, 209, 210, 212, 215, 217, 218, 219, 223, 224, 225, 226]

theorem transferred : RawEntry witness split 64627 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64627 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64627 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64627) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64627+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64627) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64627 frame ∧
      Highway (fun i => orbit v (64627+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x265
