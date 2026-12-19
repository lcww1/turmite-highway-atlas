import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder314 146 0xb00000000000100200000100200000000000000100000100200300400000000000100200300400500000100000100000000000000100200000100000000000000000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3821
#last_grid gridOrder314 runOrder314

namespace Order314
def rule := Lift.literal 145 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 113, 114, 116, 118, 124, 125, 126, 131, 133, 134, 135, 136, 139, 142, 143, 144]
def split : Second.Split 10 := ⟨4,7,4,3,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000000000100200000100200000000000000100000100200300400000000000100200300400500000100000100000000000000100200000100000000000000000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 113, 114, 116, 118, 124, 125, 126, 131, 133, 134, 135, 136, 139, 142, 143, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 113, 114, 116, 118, 124, 125, 126, 131, 133, 134, 135, 136, 139, 142, 143, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 3821 (start 21) gridOrder314 := runOrder314

theorem grid : Lift.gate 146 13 21 frame split 28599
    (Carrier.stop 146 schedule gridOrder314) = true := by decide +kernel

theorem entered : Lift.Entry rule 28599 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,34,30⟩ 145 21 28599
    (Carrier.stop 146 schedule gridOrder314) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28599 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28599 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 113, 114, 116, 118, 124, 125, 126, 131, 133, 134, 135, 136, 139, 142, 143, 144]

theorem transferred : RawEntry witness split 28599 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28599 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28599 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28599) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28599+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28599) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28599 frame ∧
      Highway (fun i => orbit v (28599+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order314
