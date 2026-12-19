import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x595 238 0xe00000100200300000100000000100200000000000000000000000100000000000000100200000000100200000100200000100200300000000000100200000100000000100000100000000000000100200000000100200000000000000000100200300000100200000000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 30 "" 16384 13779
#last_grid gridRef15x595 runRef15x595

namespace Ref15x595
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 230, 232, 236]
def split : Second.Split 13 := ⟨3,6,7,7,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200300000100000000100200000000000000000000000100000000000000100200000000100200000100200000100200300000000000100200000100000000100000100000000000000100200000000100200000000000000000100200300000100200000000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 230, 232, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 230, 232, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 13779 (start 30) gridRef15x595 := runRef15x595

theorem grid : Lift.gate 238 13 30 frame split 83887
    (Carrier.stop 238 schedule gridRef15x595) = true := by decide +kernel

theorem entered : Lift.Entry rule 83887 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-14,47,35⟩ 237 30 83887
    (Carrier.stop 238 schedule gridRef15x595) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83887 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83887 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 230, 232, 236]

theorem transferred : RawEntry witness split 83887 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83887 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83887 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83887) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83887+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83887) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83887 frame ∧
      Highway (fun i => orbit v (83887+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x595
