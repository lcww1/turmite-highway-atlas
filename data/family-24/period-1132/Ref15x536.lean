import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x536 183 0xe00f01001100000100000100200300400000000100000100200000100000100200000100000100200300000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 4840
#last_grid gridRef15x536 runRef15x536

namespace Ref15x536
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 163, 165, 168, 170, 171, 176, 178]
def split : Second.Split 13 := ⟨7,9,9,3,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00f01001100000100000100200300400000000100000100200000100000100200000100000100200300000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 163, 165, 168, 170, 171, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 163, 165, 168, 170, 171, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 4840 (start 15) gridRef15x536 := runRef15x536

theorem grid : Lift.gate 183 13 15 frame split 38113
    (Carrier.stop 183 schedule gridRef15x536) = true := by decide +kernel

theorem entered : Lift.Entry rule 38113 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,31,32⟩ 182 15 38113
    (Carrier.stop 183 schedule gridRef15x536) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38113 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38113 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 163, 165, 168, 170, 171, 176, 178]

theorem transferred : RawEntry witness split 38113 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38113 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38113 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38113) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38113+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38113) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38113 frame ∧
      Highway (fun i => orbit v (38113+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x536
