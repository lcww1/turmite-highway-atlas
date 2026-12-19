import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder306 130 0xb00c00d00e00f01000000000000100000000100000000000000000000000100200300000100200000100000100000000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 3003
#last_grid gridOrder306 runOrder306

namespace Order306
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 106, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123]
def split : Second.Split 10 := ⟨4,8,1,3,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00e00f01000000000000100000000100000000000000000000000100200300000100200000100000100000000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 106, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 106, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 3003 (start 12) gridOrder306 := runOrder306

theorem grid : Lift.gate 130 16 12 frame split 24915
    (Carrier.stop 130 schedule gridOrder306) = true := by decide +kernel

theorem entered : Lift.Entry rule 24915 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,28,31⟩ 129 12 24915
    (Carrier.stop 130 schedule gridOrder306) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24915 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24915 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 123 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 106, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123]

theorem transferred : RawEntry witness split 24915 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24915 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24915 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24915) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24915+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24915) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24915 frame ∧
      Highway (fun i => orbit v (24915+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order306
