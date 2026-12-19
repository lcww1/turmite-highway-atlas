import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder372 128 0xb00c00000000100000100200300400000100200300400000100200000100000100000000000000100200000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 2593
#last_grid gridOrder372 runOrder372

namespace Order372
def rule := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 102, 103, 104, 105, 107, 109, 112, 117, 122, 124, 125]
def split : Second.Split 10 := ⟨4,2,1,3,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00000000100000100200300400000100200300400000100200000100000100000000000000100200000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 102, 103, 104, 105, 107, 109, 112, 117, 122, 124, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=127) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 102, 103, 104, 105, 107, 109, 112, 117, 122, 124, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 2593 (start 21) gridOrder372 := runOrder372

theorem grid : Lift.gate 128 13 21 frame split 22639
    (Carrier.stop 128 schedule gridOrder372) = true := by decide +kernel

theorem entered : Lift.Entry rule 22639 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,31,30⟩ 127 21 22639
    (Carrier.stop 128 schedule gridOrder372) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22639 ≤ 127 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22639 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 102, 103, 104, 105, 107, 109, 112, 117, 122, 124, 125]

theorem transferred : RawEntry witness split 22639 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22639 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22639 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22639) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22639+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22639) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 127 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22639 frame ∧
      Highway (fun i => orbit v (22639+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=127) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order372
