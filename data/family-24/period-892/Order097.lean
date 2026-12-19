import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder097 127 0xb00c00000000000100000100000100200300400500600700000100200300400500600700800900a00b00000100200000100200000100200300400000100000100000100200300400000100000000000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2958
#last_grid gridOrder097 runOrder097

namespace Order097
def rule := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 118, 120, 122, 123, 124]
def split : Second.Split 10 := ⟨7,0,1,0,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xb00c00000000000100000100000100200300400500600700000100200300400500600700800900a00b00000100200000100200000100200300400000100000100000100200300400000100000000000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 118, 120, 122, 123, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 118, 120, 122, 123, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 2958 (start 12) gridOrder097 := runOrder097

theorem grid : Lift.gate 127 13 12 frame split 28349
    (Carrier.stop 127 schedule gridOrder097) = true := by decide +kernel

theorem entered : Lift.Entry rule 28349 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,29,35⟩ 126 12 28349
    (Carrier.stop 127 schedule gridOrder097) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28349 ≤ 126 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28349 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 118, 120, 122, 123, 124]

theorem transferred : RawEntry witness split 28349 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28349 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28349 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28349) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28349+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28349) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 126 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28349 frame ∧
      Highway (fun i => orbit v (28349+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=126) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order097
