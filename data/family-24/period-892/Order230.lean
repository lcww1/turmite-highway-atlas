import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder230 115 0xb00c00000100000000100200300400500600700800900000100200000100000000000000100200300400000100200300000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1161
#last_grid gridOrder230 runOrder230

namespace Order230
def rule := Lift.literal 114 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 109, 110, 112]
def split : Second.Split 10 := ⟨2,2,10,5,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000100000000100200300400500600700800900000100200000100000000000000100200300400000100200300000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 109, 110, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=114) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 109, 110, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 1161 (start 11) gridOrder230 := runOrder230

theorem grid : Lift.gate 115 13 11 frame split 13343
    (Carrier.stop 115 schedule gridOrder230) = true := by decide +kernel

theorem entered : Lift.Entry rule 13343 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,24,24⟩ 114 11 13343
    (Carrier.stop 115 schedule gridOrder230) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13343 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13343 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 109, 110, 112]

theorem transferred : RawEntry witness split 13343 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13343 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13343 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13343) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13343+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13343) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13343 frame ∧
      Highway (fun i => orbit v (13343+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order230
