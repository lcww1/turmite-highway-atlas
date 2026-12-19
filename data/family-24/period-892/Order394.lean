import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder394 133 0xb00000000100200000000100000100200300000000000000000000000000100000100200300000100200000000000100000000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 2741
#last_grid gridOrder394 runOrder394

namespace Order394
def rule := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 111, 113, 114, 115, 116, 117, 118, 119, 120, 124, 126, 127, 130, 131]
def split : Second.Split 10 := ⟨4,0,1,3,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000000100200000000100000100200300000000000000000000000000100000100200300000100200000000000100000000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 111, 113, 114, 115, 116, 117, 118, 119, 120, 124, 126, 127, 130, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 111, 113, 114, 115, 116, 117, 118, 119, 120, 124, 126, 127, 130, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 2741 (start 21) gridOrder394 := runOrder394

theorem grid : Lift.gate 133 13 21 frame split 22779
    (Carrier.stop 133 schedule gridOrder394) = true := by decide +kernel

theorem entered : Lift.Entry rule 22779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,32,29⟩ 132 21 22779
    (Carrier.stop 133 schedule gridOrder394) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22779 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 111, 113, 114, 115, 116, 117, 118, 119, 120, 124, 126, 127, 130, 131]

theorem transferred : RawEntry witness split 22779 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22779 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22779+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22779 frame ∧
      Highway (fun i => orbit v (22779+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order394
