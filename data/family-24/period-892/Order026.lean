import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder026 166 0xb00000100000000100200000100200000000100200300400500600700000100200000000000000000000000000100000000000100200000100000000100000100200300400000100200300400500600000100000000000000000000000100000000000100000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 7436
#last_grid gridOrder026 runOrder026

namespace Order026
def rule := Lift.literal 165 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 119, 124, 126, 127, 129, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 146, 154, 155, 158, 161, 162, 164]
def split : Second.Split 10 := ⟨7,6,6,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000100000000100200000100200000000100200300400500600700000100200000000000000000000000000100000000000100200000100000000100000100200300400000100200300400500600000100000000000000000000000100000000000100000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 119, 124, 126, 127, 129, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 146, 154, 155, 158, 161, 162, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=165) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 119, 124, 126, 127, 129, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 146, 154, 155, 158, 161, 162, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 7436 (start 24) gridOrder026 := runOrder026

theorem grid : Lift.gate 166 14 24 frame split 51905
    (Carrier.stop 166 schedule gridOrder026) = true := by decide +kernel

theorem entered : Lift.Entry rule 51905 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,44,36⟩ 165 24 51905
    (Carrier.stop 166 schedule gridOrder026) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51905 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51905 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 119, 124, 126, 127, 129, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 146, 154, 155, 158, 161, 162, 164]

theorem transferred : RawEntry witness split 51905 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51905 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51905 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51905) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51905+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51905) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51905 frame ∧
      Highway (fun i => orbit v (51905+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order026
