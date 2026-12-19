import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x071 183 0xe00f01001101201301401501600000000100200000100000100200000000100000000100200300000000100200300400000000100200000100200300000100000100200000000000100200300400000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 3619
#last_grid gridRef15x071 runRef15x071

namespace Ref15x071
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 135, 136, 137, 140, 142, 146, 149, 150, 155, 156, 160, 161, 163, 164, 167, 169, 172, 173]
def split : Second.Split 13 := ⟨0,5,1,10,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xe00f01001101201301401501600000000100200000100000100200000000100000000100200300000000100200300400000000100200000100200300000100000100200000000000100200300400000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 135, 136, 137, 140, 142, 146, 149, 150, 155, 156, 160, 161, 163, 164, 167, 169, 172, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 135, 136, 137, 140, 142, 146, 149, 150, 155, 156, 160, 161, 163, 164, 167, 169, 172, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 3619 (start 12) gridRef15x071 := runRef15x071

theorem grid : Lift.gate 183 19 12 frame split 37944
    (Carrier.stop 183 schedule gridRef15x071) = true := by decide +kernel

theorem entered : Lift.Entry rule 37944 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,36,35⟩ 182 12 37944
    (Carrier.stop 183 schedule gridRef15x071) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37944 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37944 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 135, 136, 137, 140, 142, 146, 149, 150, 155, 156, 160, 161, 163, 164, 167, 169, 172, 173]

theorem transferred : RawEntry witness split 37944 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37944 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37944 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37944) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37944+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37944) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37944 frame ∧
      Highway (fun i => orbit v (37944+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x071
