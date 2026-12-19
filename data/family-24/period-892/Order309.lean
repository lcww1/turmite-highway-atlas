import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder309 132 0xb00c00000000100000100200300000000100200300400000100200300000000000000100000000000100000100200000000100000000100200000000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2237
#last_grid gridOrder309 runOrder309

namespace Order309
def rule := Lift.literal 131 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 96, 97, 99, 100, 103, 105, 106, 107, 109, 110, 111, 112, 116, 121, 122, 126, 128, 129]
def split : Second.Split 10 := ⟨4,7,9,3,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000000100000100200300000000100200300400000100200300000000000000100000000000100000100200000000100000000100200000000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 96, 97, 99, 100, 103, 105, 106, 107, 109, 110, 111, 112, 116, 121, 122, 126, 128, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 96, 97, 99, 100, 103, 105, 106, 107, 109, 110, 111, 112, 116, 121, 122, 126, 128, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 2237 (start 11) gridOrder309 := runOrder309

theorem grid : Lift.gate 132 14 11 frame split 20675
    (Carrier.stop 132 schedule gridOrder309) = true := by decide +kernel

theorem entered : Lift.Entry rule 20675 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,28⟩ 131 11 20675
    (Carrier.stop 132 schedule gridOrder309) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20675 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20675 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 96, 97, 99, 100, 103, 105, 106, 107, 109, 110, 111, 112, 116, 121, 122, 126, 128, 129]

theorem transferred : RawEntry witness split 20675 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20675 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20675 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20675) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20675+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20675) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20675 frame ∧
      Highway (fun i => orbit v (20675+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order309
