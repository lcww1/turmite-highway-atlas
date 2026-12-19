import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x700 163 0xe00f00000000100000000000000100200300400500000100200300400000000100000000100200000100000100000000000100200300000000100000100000100200000000100200300400500600000100000000100200300400500000100200300000100200000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 3917
#last_grid gridRef15x700 runRef15x700

namespace Ref15x700
def rule := Lift.literal 162 [13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 136, 139, 140, 142, 143, 148, 154, 155, 156, 157, 159, 160]
def split : Second.Split 13 := ⟨4,2,0,6,9,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f00000000100000000000000100200300400500000100200300400000000100000000100200000100000100000000000100200300000000100000100000100200000000100200300400500600000100000000100200300400500000100200300000100200000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 136, 139, 140, 142, 143, 148, 154, 155, 156, 157, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 136, 139, 140, 142, 143, 148, 154, 155, 156, 157, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 3917 (start 22) gridRef15x700 := runRef15x700

theorem grid : Lift.gate 163 15 22 frame split 49295
    (Carrier.stop 163 schedule gridRef15x700) = true := by decide +kernel

theorem entered : Lift.Entry rule 49295 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-14,36,41⟩ 162 22 49295
    (Carrier.stop 163 schedule gridRef15x700) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49295 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49295 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 136, 139, 140, 142, 143, 148, 154, 155, 156, 157, 159, 160]

theorem transferred : RawEntry witness split 49295 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49295 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49295 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49295) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49295+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49295) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49295 frame ∧
      Highway (fun i => orbit v (49295+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x700
