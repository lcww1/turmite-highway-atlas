import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x369 205 0xf00000100200300400000100200300000000000100000100000000000100000000000000000000100200300000100200300400500000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 6752
#last_grid gridRef16x369 runRef16x369

namespace Ref16x369
def rule := Lift.literal 204 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 175, 179, 180, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 194, 198, 203]
def split : Second.Split 14 := ⟨1,11,9,10,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000100200300400000100200300000000000100000100000000000100000000000000000000100200300000100200300400500000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 175, 179, 180, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 194, 198, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=204) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 175, 179, 180, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 194, 198, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 6752 (start 16) gridRef16x369 := runRef16x369

theorem grid : Lift.gate 205 35 16 frame split 60218
    (Carrier.stop 205 schedule gridRef16x369) = true := by decide +kernel

theorem entered : Lift.Entry rule 60218 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,33,46⟩ 204 16 60218
    (Carrier.stop 205 schedule gridRef16x369) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60218 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60218 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 175, 179, 180, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 194, 198, 203]

theorem transferred : RawEntry witness split 60218 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60218 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60218 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=60218) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60218+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=60218) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60218 frame ∧
      Highway (fun i => orbit v (60218+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x369
