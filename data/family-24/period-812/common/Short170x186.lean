import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort170x186 199 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900000100200000100200000100200300000100200300400500000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 39 "" 16384 8741
#last_grid gridShort170x186 runShort170x186

namespace Short170x186
def rule := Lift.literal 198 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 159, 163, 166, 169, 179, 190]
def split : Second.Split 9 := ⟨4,5,3,2,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900000100200000100200000100200300000100200300400500000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 159, 163, 166, 169, 179, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=198) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 159, 163, 166, 169, 179, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 8741 (start 39) gridShort170x186 := runShort170x186

theorem grid : Lift.gate 199 14 39 frame split 61625
    (Carrier.stop 199 schedule gridShort170x186) = true := by decide +kernel

theorem entered : Lift.Entry rule 61625 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-35,-15,48,40⟩ 198 39 61625
    (Carrier.stop 199 schedule gridShort170x186) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61625 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61625 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 159, 163, 166, 169]

theorem transferred : RawEntry witness split 61625 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61625 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61625 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61625) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61625+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61625) transferred.1.lift transferred.2

theorem length : witness.turns.length = 170 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short170x186
