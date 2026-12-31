import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort171x206 192 0xa00b00c00d00e00f01001101201301400000100200300400500600700800900000000100200000000000000100200000100200300000100200000000000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 9517
#last_grid gridShort171x206 runShort171x206

namespace Short171x206
def rule := Lift.literal 191 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 152, 153, 156, 160, 163, 164, 165, 166, 169, 170, 180]
def split : Second.Split 9 := ⟨4,3,3,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201301400000100200300400500600700800900000000100200000000000000100200000100200300000100200000000000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 152, 153, 156, 160, 163, 164, 165, 166, 169, 170, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=191) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 152, 153, 156, 160, 163, 164, 165, 166, 169, 170, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 9517 (start 27) gridShort171x206 := runShort171x206

theorem grid : Lift.gate 192 17 27 frame split 67573
    (Carrier.stop 192 schedule gridShort171x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 67573 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-20,39,48⟩ 191 27 67573
    (Carrier.stop 192 schedule gridShort171x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67573 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67573 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 152, 153, 156, 160, 163, 164, 165, 166, 169, 170]

theorem transferred : RawEntry witness split 67573 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67573 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67573 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=67573) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67573+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=67573) transferred.1.lift transferred.2

theorem length : witness.turns.length = 171 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short171x206
