import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x611 250 0xf01000000100200000000100000100000000000100200000100200300000000000000000000100000000100000000100200000000000000100000000100000000100000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 10632
#last_grid gridRef16x611 runRef16x611

namespace Ref16x611
def rule := Lift.literal 249 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 208, 210, 211, 213, 214, 215, 216, 219, 220, 222, 223, 225, 226, 227, 228, 229, 230, 234, 237, 238, 239, 241, 243, 244, 247]
def split : Second.Split 14 := ⟨3,1,11,8,11,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf01000000100200000000100000100000000000100200000100200300000000000000000000100000000100000000100200000000000000100000000100000000100000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 208, 210, 211, 213, 214, 215, 216, 219, 220, 222, 223, 225, 226, 227, 228, 229, 230, 234, 237, 238, 239, 241, 243, 244, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=249) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 208, 210, 211, 213, 214, 215, 216, 219, 220, 222, 223, 225, 226, 227, 228, 229, 230, 234, 237, 238, 239, 241, 243, 244, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 10632 (start 26) gridRef16x611 := runRef16x611

theorem grid : Lift.gate 250 15 26 frame split 84793
    (Carrier.stop 250 schedule gridRef16x611) = true := by decide +kernel

theorem entered : Lift.Entry rule 84793 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-25,50,42⟩ 249 26 84793
    (Carrier.stop 250 schedule gridRef16x611) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84793 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84793 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 208, 210, 211, 213, 214, 215, 216, 219, 220, 222, 223, 225, 226, 227, 228, 229, 230, 234, 237, 238, 239, 241, 243, 244, 247]

theorem transferred : RawEntry witness split 84793 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84793 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84793 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84793) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84793+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84793) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84793 frame ∧
      Highway (fun i => orbit v (84793+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x611
