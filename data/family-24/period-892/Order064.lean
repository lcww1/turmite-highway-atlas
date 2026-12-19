import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder064 142 0xb00c00d00000100000100000100000100000100200300000100000100000000000000100000100200000100200000000100000000000100000000000000000000100000100000100200000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 4527
#last_grid gridOrder064 runOrder064

namespace Order064
def rule := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 95, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 114, 117, 119, 120, 121, 122, 124, 126, 130, 132, 134, 136, 138]
def split : Second.Split 10 := ⟨0,5,9,7,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00000100000100000100000100000100200300000100000100000000000000100000100200000100200000000100000000000100000000000000000000100000100000100200000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 95, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 114, 117, 119, 120, 121, 122, 124, 126, 130, 132, 134, 136, 138]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 95, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 114, 117, 119, 120, 121, 122, 124, 126, 130, 132, 134, 136, 138]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 4527 (start 15) gridOrder064 := runOrder064

theorem grid : Lift.gate 142 14 15 frame split 36071
    (Carrier.stop 142 schedule gridOrder064) = true := by decide +kernel

theorem entered : Lift.Entry rule 36071 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-21,34,35⟩ 141 15 36071
    (Carrier.stop 142 schedule gridOrder064) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36071 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36071 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 138 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 95, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 114, 117, 119, 120, 121, 122, 124, 126, 130, 132, 134, 136, 138]

theorem transferred : RawEntry witness split 36071 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36071 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36071 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36071) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36071+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36071) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36071 frame ∧
      Highway (fun i => orbit v (36071+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order064
