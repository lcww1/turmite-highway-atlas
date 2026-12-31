import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort173x226 197 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900000000100200000000100200000100200300000100200000100000100000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 30 "" 16384 8875
#last_grid gridShort173x226 runShort173x226

namespace Short173x226
def rule := Lift.literal 196 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 157, 160, 164, 167, 168, 171, 172, 182, 193]
def split : Second.Split 9 := ⟨4,1,3,2,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900000000100200000000100200000100200300000100200000100000100000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 157, 160, 164, 167, 168, 171, 172, 182, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=196) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 157, 160, 164, 167, 168, 171, 172, 182, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 8875 (start 30) gridShort173x226 := runShort173x226

theorem grid : Lift.gate 197 19 30 frame split 61161
    (Carrier.stop 197 schedule gridShort173x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 61161 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-15,39,45⟩ 196 30 61161
    (Carrier.stop 197 schedule gridShort173x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61161 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61161 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 157, 160, 164, 167, 168, 171, 172]

theorem transferred : RawEntry witness split 61161 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61161 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61161 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61161) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61161+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61161) transferred.1.lift transferred.2

theorem length : witness.turns.length = 173 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short173x226
