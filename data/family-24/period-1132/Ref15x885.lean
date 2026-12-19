import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x885 216 0xe00f01000000000100200000000100200300400500600700800000000100200300400500000000000000100200000000000100200000100000000100200300400500000100000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 7004
#last_grid gridRef15x885 runRef15x885

namespace Ref15x885
def rule := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 180, 183, 184, 185, 188, 189, 190, 191, 197, 198, 207, 208, 211, 212]
def split : Second.Split 13 := ⟨5,3,3,5,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00f01000000000100200000000100200300400500600700800000000100200300400500000000000000100200000000000100200000100000000100200300400500000100000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 180, 183, 184, 185, 188, 189, 190, 191, 197, 198, 207, 208, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 180, 183, 184, 185, 188, 189, 190, 191, 197, 198, 207, 208, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 7004 (start 22) gridRef15x885 := runRef15x885

theorem grid : Lift.gate 216 13 22 frame split 52717
    (Carrier.stop 216 schedule gridRef15x885) = true := by decide +kernel

theorem entered : Lift.Entry rule 52717 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,36,34⟩ 215 22 52717
    (Carrier.stop 216 schedule gridRef15x885) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52717 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52717 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 180, 183, 184, 185, 188, 189, 190, 191, 197, 198, 207, 208, 211, 212]

theorem transferred : RawEntry witness split 52717 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52717 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52717 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52717) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52717+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52717) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52717 frame ∧
      Highway (fun i => orbit v (52717+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x885
