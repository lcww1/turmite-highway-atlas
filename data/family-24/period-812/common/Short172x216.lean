import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort172x216 211 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000000100200300400500600700000100200000000100000100200000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 12854
#last_grid gridShort172x216 runShort172x216

namespace Short172x216
def rule := Lift.literal 210 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 156, 157, 160, 168, 169, 181, 192, 203]
def split : Second.Split 9 := ⟨2,5,6,4,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00f01000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000000100200300400500600700000100200000000100000100200000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 156, 157, 160, 168, 169, 181, 192, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=210) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 156, 157, 160, 168, 169, 181, 192, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 12854 (start 25) gridShort172x216 := runShort172x216

theorem grid : Lift.gate 211 28 25 frame split 97647
    (Carrier.stop 211 schedule gridShort172x216) = true := by decide +kernel

theorem entered : Lift.Entry rule 97647 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-36,45,58⟩ 210 25 97647
    (Carrier.stop 211 schedule gridShort172x216) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97647 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97647 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 154, 156, 157, 160, 168, 169]

theorem transferred : RawEntry witness split 97647 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97647 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97647 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=97647) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97647+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=97647) transferred.1.lift transferred.2

theorem length : witness.turns.length = 172 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short172x216
