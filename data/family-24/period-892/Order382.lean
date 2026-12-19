import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder382 177 0xb00000000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200300000000100000100000100000000000000000000100200300400500000000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 6773
#last_grid gridOrder382 runOrder382

namespace Order382
def rule := Lift.literal 176 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 75, 81, 82, 83, 84, 85, 86, 88, 90, 92, 93, 97, 99, 110, 122, 134, 146, 158, 169, 170, 171, 173, 174, 175]
def split : Second.Split 10 := ⟨4,1,2,3,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xb00000000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200300000000100000100000100000000000000000000100200300400500000000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 75, 81, 82, 83, 84, 85, 86, 88, 90, 92, 93, 97, 99, 110, 122, 134, 146, 158, 169, 170, 171, 173, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=176) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 75, 81, 82, 83, 84, 85, 86, 88, 90, 92, 93, 97, 99, 110, 122, 134, 146, 158, 169, 170, 171, 173, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 6773 (start 17) gridOrder382 := runOrder382

theorem grid : Lift.gate 177 21 17 frame split 51263
    (Carrier.stop 177 schedule gridOrder382) = true := by decide +kernel

theorem entered : Lift.Entry rule 51263 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,41,36⟩ 176 17 51263
    (Carrier.stop 177 schedule gridOrder382) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51263 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51263 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 75, 81, 82, 83, 84, 85, 86, 88, 90, 92, 93, 97, 99]

theorem transferred : RawEntry witness split 51263 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51263 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51263 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51263) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51263+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51263) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51263 frame ∧
      Highway (fun i => orbit v (51263+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order382
