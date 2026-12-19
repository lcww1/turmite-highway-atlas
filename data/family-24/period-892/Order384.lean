import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder384 118 0xb00c00d00e00000000000100000100000100000100200000100200000000100200000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1293
#last_grid gridOrder384 runOrder384

namespace Order384
def rule := Lift.literal 117 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 98, 99, 102, 105, 107, 109, 111, 112, 113]
def split : Second.Split 10 := ⟨3,7,10,4,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00000000000100000100000100000100200000100200000000100200000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 98, 99, 102, 105, 107, 109, 111, 112, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=117) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 98, 99, 102, 105, 107, 109, 111, 112, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 1293 (start 11) gridOrder384 := runOrder384

theorem grid : Lift.gate 118 13 11 frame split 14111
    (Carrier.stop 118 schedule gridOrder384) = true := by decide +kernel

theorem entered : Lift.Entry rule 14111 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 117 11 14111
    (Carrier.stop 118 schedule gridOrder384) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14111 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14111 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 98, 99, 102, 105, 107, 109, 111, 112, 113]

theorem transferred : RawEntry witness split 14111 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14111 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14111 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14111) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14111+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14111) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14111 frame ∧
      Highway (fun i => orbit v (14111+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order384
