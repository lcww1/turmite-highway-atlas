import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x569 164 0xe00f01000000100200000100000000100200300400500000100200000000000100000000000100000100000100000000100000000100200000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 2974
#last_grid gridRef15x569 runRef15x569

namespace Ref15x569
def rule := Lift.literal 163 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 129, 130, 132, 133, 135, 137, 139, 140, 141, 143, 144, 145, 148, 154, 155, 157, 160]
def split : Second.Split 13 := ⟨3,4,9,7,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00f01000000100200000100000000100200300400500000100200000000000100000000000100000100000100000000100000000100200000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 129, 130, 132, 133, 135, 137, 139, 140, 141, 143, 144, 145, 148, 154, 155, 157, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=163) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 129, 130, 132, 133, 135, 137, 139, 140, 141, 143, 144, 145, 148, 154, 155, 157, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 2974 (start 14) gridRef15x569 := runRef15x569

theorem grid : Lift.gate 164 13 14 frame split 25989
    (Carrier.stop 164 schedule gridRef15x569) = true := by decide +kernel

theorem entered : Lift.Entry rule 25989 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,26,28⟩ 163 14 25989
    (Carrier.stop 164 schedule gridRef15x569) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25989 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25989 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 129, 130, 132, 133, 135, 137, 139, 140, 141, 143, 144, 145, 148, 154, 155, 157, 160]

theorem transferred : RawEntry witness split 25989 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25989 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25989 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=25989) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25989+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=25989) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25989 frame ∧
      Highway (fun i => orbit v (25989+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x569
