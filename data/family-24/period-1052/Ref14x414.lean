import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x414 180 0xd00000000000000000000000000100000100200000000000100000000100000100200000100000000100000100200300400500600700000000000000100000100200000000000000000100000100000100000100200300000000000000000000000100000000100200300000100200300000000100200300000000000000000000100200000000100200000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 7514
#last_grid gridRef14x414 runRef14x414

namespace Ref14x414
def rule := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 151, 153, 154, 156, 159, 161, 162, 164, 165, 166, 169, 171, 172, 173, 174, 175, 176, 177, 178]
def split : Second.Split 12 := ⟨7,1,1,2,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000000000000000000000100000100200000000000100000000100000100200000100000000100000100200300400500600700000000000000100000100200000000000000000100000100000100000100200300000000000000000000000100000000100200300000100200300000000100200300000000000000000000100200000000100200000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 151, 153, 154, 156, 159, 161, 162, 164, 165, 166, 169, 171, 172, 173, 174, 175, 176, 177, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 151, 153, 154, 156, 159, 161, 162, 164, 165, 166, 169, 171, 172, 173, 174, 175, 176, 177, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 7514 (start 18) gridRef14x414 := runRef14x414

theorem grid : Lift.gate 180 23 18 frame split 56058
    (Carrier.stop 180 schedule gridRef14x414) = true := by decide +kernel

theorem entered : Lift.Entry rule 56058 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,36,37⟩ 179 18 56058
    (Carrier.stop 180 schedule gridRef14x414) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56058 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56058 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 151, 153, 154, 156, 159, 161, 162, 164, 165, 166, 169, 171, 172, 173, 174, 175, 176, 177, 178]

theorem transferred : RawEntry witness split 56058 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56058 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56058 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=56058) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56058+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=56058) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56058 frame ∧
      Highway (fun i => orbit v (56058+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x414
