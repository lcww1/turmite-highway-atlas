import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort172x226 231 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100200000000000000000000000100000100200300000100000100200000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 13488
#last_grid gridShort172x226 runShort172x226

namespace Short172x226
def rule := Lift.literal 230 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 154, 156, 160, 162, 163, 164, 165, 166, 167, 168, 171, 181, 192, 203, 214, 225]
def split : Second.Split 9 := ⟨2,6,6,4,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100200000000000000000000000100000100200300000100000100200000000000100000100000100000100200000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 154, 156, 160, 162, 163, 164, 165, 166, 167, 168, 171, 181, 192, 203, 214, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=230) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 154, 156, 160, 162, 163, 164, 165, 166, 167, 168, 171, 181, 192, 203, 214, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 13488 (start 26) gridShort172x226 := runShort172x226

theorem grid : Lift.gate 231 31 26 frame split 98847
    (Carrier.stop 231 schedule gridShort172x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 98847 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-33,46,58⟩ 230 26 98847
    (Carrier.stop 231 schedule gridShort172x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98847 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98847 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 143, 145, 147, 149, 150, 151, 154, 156, 160, 162, 163, 164, 165, 166, 167, 168, 171]

theorem transferred : RawEntry witness split 98847 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98847 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98847 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=98847) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98847+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=98847) transferred.1.lift transferred.2

theorem length : witness.turns.length = 172 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short172x226
