import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x858 234 0xe00f00000000000100200300400000100200300400000000000000100200000000000100000000000000100000100000100000100200300000100000100200000100000100200000000100200000000000100000000000000100200300000100000000100200300000100200300000100000100200300000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 14059
#last_grid gridRef15x858 runRef15x858

namespace Ref15x858
def rule := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 164, 168, 169, 171, 175, 176, 177, 178, 180, 181, 182, 185, 186, 189, 191, 194, 196, 200, 202, 204, 206, 207, 208, 209, 211, 212, 213, 216, 217, 218, 219, 224, 229, 230, 231]
def split : Second.Split 13 := ⟨5,1,4,5,10,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xe00f00000000000100200300400000100200300400000000000000100200000000000100000000000000100000100000100000100200300000100000100200000100000100200000000100200000000000100000000000000100200300000100000000100200300000100200300000100000100200300000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 164, 168, 169, 171, 175, 176, 177, 178, 180, 181, 182, 185, 186, 189, 191, 194, 196, 200, 202, 204, 206, 207, 208, 209, 211, 212, 213, 216, 217, 218, 219, 224, 229, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 164, 168, 169, 171, 175, 176, 177, 178, 180, 181, 182, 185, 186, 189, 191, 194, 196, 200, 202, 204, 206, 207, 208, 209, 211, 212, 213, 216, 217, 218, 219, 224, 229, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 14059 (start 18) gridRef15x858 := runRef15x858

theorem grid : Lift.gate 234 19 18 frame split 90691
    (Carrier.stop 234 schedule gridRef15x858) = true := by decide +kernel

theorem entered : Lift.Entry rule 90691 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-26,39,49⟩ 233 18 90691
    (Carrier.stop 234 schedule gridRef15x858) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90691 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90691 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 164, 168, 169, 171, 175, 176, 177, 178, 180, 181, 182, 185, 186, 189, 191, 194, 196, 200, 202, 204, 206, 207, 208, 209, 211, 212, 213, 216, 217, 218, 219, 224, 229, 230, 231]

theorem transferred : RawEntry witness split 90691 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90691 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90691 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=90691) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90691+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=90691) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90691 frame ∧
      Highway (fun i => orbit v (90691+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x858
