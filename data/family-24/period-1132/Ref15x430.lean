import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x430 232 0xe00f00000100000000100000000100000000100200000000100000100200000000100200300000100200300400000100000100200300400500600000100200300400500600000000000000000100200300000100000100200000000000100000100200300400500600000100200000000000000100000000100200300400000000000000100000100200300400500600700800000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 32 "" 16384 15137
#last_grid gridRef15x430 runRef15x430

namespace Ref15x430
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 146, 147, 152, 153, 155, 156, 157, 158, 161, 168, 170, 171, 172, 175, 177, 181, 182, 183, 184, 185, 192, 199, 201, 206, 210, 211, 214, 216, 217, 220, 221, 223, 224, 226, 227, 229]
def split : Second.Split 13 := ⟨2,6,10,8,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000100000000100000000100000000100200000000100000100200000000100200300000100200300400000100000100200300400500600000100200300400500600000000000000000100200300000100000100200000000000100000100200300400500600000100200000000000000100000000100200300400000000000000100000100200300400500600700800000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 146, 147, 152, 153, 155, 156, 157, 158, 161, 168, 170, 171, 172, 175, 177, 181, 182, 183, 184, 185, 192, 199, 201, 206, 210, 211, 214, 216, 217, 220, 221, 223, 224, 226, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 146, 147, 152, 153, 155, 156, 157, 158, 161, 168, 170, 171, 172, 175, 177, 181, 182, 183, 184, 185, 192, 199, 201, 206, 210, 211, 214, 216, 217, 220, 221, 223, 224, 226, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 15137 (start 32) gridRef15x430 := runRef15x430

theorem grid : Lift.gate 232 13 32 frame split 98631
    (Carrier.stop 232 schedule gridRef15x430) = true := by decide +kernel

theorem entered : Lift.Entry rule 98631 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-14,50,44⟩ 231 32 98631
    (Carrier.stop 232 schedule gridRef15x430) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98631 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98631 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 146, 147, 152, 153, 155, 156, 157, 158, 161, 168, 170, 171, 172, 175, 177, 181, 182, 183, 184, 185, 192, 199, 201, 206, 210, 211, 214, 216, 217, 220, 221, 223, 224, 226, 227, 229]

theorem transferred : RawEntry witness split 98631 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98631 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98631 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98631) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98631+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98631) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98631 frame ∧
      Highway (fun i => orbit v (98631+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x430
