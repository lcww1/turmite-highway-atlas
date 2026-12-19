import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x545 154 0xd00e00000000000000100000100200300000100000100200300400000100000000100200000000100200300000100200000100200000100000000000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2233
#last_grid gridRef14x545 runRef14x545

namespace Ref14x545
def rule := Lift.literal 153 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 121, 124, 128, 129, 132, 133, 135, 140, 142, 146, 148, 149, 150, 151]
def split : Second.Split 12 := ⟨3,8,12,6,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000000000100000100200300000100000100200300400000100000000100200000000100200300000100200000100200000100000000000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 121, 124, 128, 129, 132, 133, 135, 140, 142, 146, 148, 149, 150, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=153) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 121, 124, 128, 129, 132, 133, 135, 140, 142, 146, 148, 149, 150, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 2233 (start 12) gridRef14x545 := runRef14x545

theorem grid : Lift.gate 154 13 12 frame split 26767
    (Carrier.stop 154 schedule gridRef14x545) = true := by decide +kernel

theorem entered : Lift.Entry rule 26767 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,32⟩ 153 12 26767
    (Carrier.stop 154 schedule gridRef14x545) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26767 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26767 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 121, 124, 128, 129, 132, 133, 135, 140, 142, 146, 148, 149, 150, 151]

theorem transferred : RawEntry witness split 26767 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26767 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26767 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=26767) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26767+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=26767) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26767 frame ∧
      Highway (fun i => orbit v (26767+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x545
