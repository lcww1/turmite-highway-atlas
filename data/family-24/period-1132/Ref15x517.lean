import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x517 187 0xe00f01001101201300000000100200000000000000100000100000100000100000100000000000100200300000100000100000000000000000100000100200300000000100200300000000000000000000100000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 3978
#last_grid gridRef15x517 runRef15x517

namespace Ref15x517
def rule := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 143, 147, 149, 150, 151, 152, 153, 155, 157, 161, 162, 163, 165, 167, 169, 171, 173, 174, 175, 176, 179, 180]
def split : Second.Split 13 := ⟨7,11,0,3,0,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00f01001101201300000000100200000000000000100000100000100000100000100000000000100200300000100000100000000000000000100000100200300000000100200300000000000000000000100000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 143, 147, 149, 150, 151, 152, 153, 155, 157, 161, 162, 163, 165, 167, 169, 171, 173, 174, 175, 176, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 143, 147, 149, 150, 151, 152, 153, 155, 157, 161, 162, 163, 165, 167, 169, 171, 173, 174, 175, 176, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3978 (start 14) gridRef15x517 := runRef15x517

theorem grid : Lift.gate 187 13 14 frame split 44021
    (Carrier.stop 187 schedule gridRef15x517) = true := by decide +kernel

theorem entered : Lift.Entry rule 44021 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-21,31,36⟩ 186 14 44021
    (Carrier.stop 187 schedule gridRef15x517) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44021 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44021 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 143, 147, 149, 150, 151, 152, 153, 155, 157, 161, 162, 163, 165, 167, 169, 171, 173, 174, 175, 176, 179, 180]

theorem transferred : RawEntry witness split 44021 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44021 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44021 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44021) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44021+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44021) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44021 frame ∧
      Highway (fun i => orbit v (44021+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x517
