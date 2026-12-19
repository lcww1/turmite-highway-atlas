import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x750 256 0xf00000100200000100000100200300000100000100000000100200300400500600000100200300000000100000100000000100000100000000000100000100000000000000000100000100000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 10623
#last_grid gridRef16x750 runRef16x750

namespace Ref16x750
def rule := Lift.literal 255 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 209, 210, 211, 212, 213, 215, 217, 218, 219, 221, 223, 224, 226, 228, 229, 233, 240, 241, 243, 245, 249, 251, 254]
def split : Second.Split 14 := ⟨8,1,14,3,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-23),.south⟩
def schedule := 0xf00000100200000100000100200300000100000100000000100200300400500600000100200300000000100000100000000100000100000000000100000100000000000000000100000100000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 256 schedule :=
  Lift.checked (k:=255) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 209, 210, 211, 212, 213, 215, 217, 218, 219, 221, 223, 224, 226, 228, 229, 233, 240, 241, 243, 245, 249, 251, 254]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=255) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 209, 210, 211, 212, 213, 215, 217, 218, 219, 221, 223, 224, 226, 228, 229, 233, 240, 241, 243, 245, 249, 251, 254]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 256 schedule 10623 (start 26) gridRef16x750 := runRef16x750

theorem grid : Lift.gate 256 15 26 frame split 84927
    (Carrier.stop 256 schedule gridRef16x750) = true := by decide +kernel

theorem entered : Lift.Entry rule 84927 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-26,50,40⟩ 255 26 84927
    (Carrier.stop 256 schedule gridRef16x750) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84927 ≤ 255 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84927 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 254 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 207, 209, 210, 211, 212, 213, 215, 217, 218, 219, 221, 223, 224, 226, 228, 229, 233, 240, 241, 243, 245, 249, 251, 254]

theorem transferred : RawEntry witness split 84927 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84927 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84927 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84927) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84927+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84927) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 255 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84927 frame ∧
      Highway (fun i => orbit v (84927+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=255) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x750
