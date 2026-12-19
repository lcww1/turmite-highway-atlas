import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder122 134 0xb00c00d00e00000000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000000100000100200300400000100200300400500600700800000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 5285
#last_grid gridOrder122 runOrder122

namespace Order122
def rule := Lift.literal 133 [10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 128, 129]
def split : Second.Split 10 := ⟨6,6,9,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(37,42),.north⟩
def schedule := 0xb00c00d00e00000000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000000100000100200300400000100200300400500600700800000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 128, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=133) (rs:=[10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 128, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 5285 (start 17) gridOrder122 := runOrder122

theorem grid : Lift.gate 134 16 17 frame split 60501
    (Carrier.stop 134 schedule gridOrder122) = true := by decide +kernel

theorem entered : Lift.Entry rule 60501 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-7,54,54⟩ 133 17 60501
    (Carrier.stop 134 schedule gridOrder122) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60501 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60501 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 129 [10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 128, 129]

theorem transferred : RawEntry witness split 60501 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60501 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60501 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60501) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60501+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60501) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60501 frame ∧
      Highway (fun i => orbit v (60501+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order122
