import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder395 127 0xb00c00000000100200300400500600700000000100000100200300000000100000000000100200300000100200000000000100200300000000000100000000100000000100200000000100200300400500600000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1753
#last_grid gridOrder395 runOrder395

namespace Order395
def rule := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 103, 104, 105, 107, 108, 112, 114, 115, 123, 124]
def split : Second.Split 10 := ⟨3,8,10,4,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000000100200300400500600700000000100000100200300000000100000000000100200300000100200000000000100200300000000000100000000100000000100200000000100200300400500600000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 103, 104, 105, 107, 108, 112, 114, 115, 123, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 103, 104, 105, 107, 108, 112, 114, 115, 123, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 1753 (start 11) gridOrder395 := runOrder395

theorem grid : Lift.gate 127 13 11 frame split 16115
    (Carrier.stop 127 schedule gridOrder395) = true := by decide +kernel

theorem entered : Lift.Entry rule 16115 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 126 11 16115
    (Carrier.stop 127 schedule gridOrder395) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16115 ≤ 126 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16115 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 103, 104, 105, 107, 108, 112, 114, 115, 123, 124]

theorem transferred : RawEntry witness split 16115 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16115 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16115 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16115) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16115+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16115) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 126 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16115 frame ∧
      Highway (fun i => orbit v (16115+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=126) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order395
