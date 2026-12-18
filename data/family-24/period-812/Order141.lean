import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder141 158 0xa00000000100000100000100200300400500000100000100000000000000000000000100000100200000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900000100000000000100000100200300400000100200000000100200300400500000000000000100000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 3468
#last_grid gridOrder141 runOrder141

namespace Order141
def rule := Lift.literal 157 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 129, 130, 133, 135, 136, 137, 138, 139, 140, 141, 143, 145, 151, 153, 155, 156]
def split : Second.Split 9 := ⟨1,6,1,5,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xa00000000100000100000100200300400500000100000100000000000000000000000100000100200000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900000100000000000100000100200300400000100200000000100200300400500000000000000100000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 129, 130, 133, 135, 136, 137, 138, 139, 140, 141, 143, 145, 151, 153, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=157) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 129, 130, 133, 135, 136, 137, 138, 139, 140, 141, 143, 145, 151, 153, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 3468 (start 11) gridOrder141 := runOrder141

theorem grid : Lift.gate 158 18 11 frame split 27102
    (Carrier.stop 158 schedule gridOrder141) = true := by decide +kernel

theorem entered : Lift.Entry rule 27102 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,31,29⟩ 157 11 27102
    (Carrier.stop 158 schedule gridOrder141) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27102 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27102 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 129, 130, 133, 135, 136, 137, 138, 139, 140, 141, 143, 145, 151, 153, 155, 156]

theorem transferred : RawEntry witness split 27102 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27102 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27102 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27102) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27102+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27102) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27102 frame ∧
      Highway (fun i => orbit v (27102+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order141
