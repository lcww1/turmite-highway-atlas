import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder125 174 0xb00000100200300000100000100000000000100200000000000000100200000000100000100000100000000100000100000000000000000100200000100000100200300000100200300400500600000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 8675
#last_grid gridOrder125 runOrder125

namespace Order125
def rule := Lift.literal 173 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 158, 159, 162, 163, 164, 166, 168, 172]
def split : Second.Split 10 := ⟨1,2,4,6,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xb00000100200300000100000100000000000100200000000000000100200000000100000100000100000000100000100000000000000000100200000100000100200300000100200300400500600000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 158, 159, 162, 163, 164, 166, 168, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=173) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 158, 159, 162, 163, 164, 166, 168, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 8675 (start 23) gridOrder125 := runOrder125

theorem grid : Lift.gate 174 15 23 frame split 56675
    (Carrier.stop 174 schedule gridOrder125) = true := by decide +kernel

theorem entered : Lift.Entry rule 56675 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,40,42⟩ 173 23 56675
    (Carrier.stop 174 schedule gridOrder125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56675 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56675 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 158, 159, 162, 163, 164, 166, 168, 172]

theorem transferred : RawEntry witness split 56675 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56675 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56675 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=56675) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56675+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=56675) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56675 frame ∧
      Highway (fun i => orbit v (56675+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order125
