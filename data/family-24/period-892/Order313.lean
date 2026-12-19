import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder313 133 0xb00c00d00e00f01000000000000000000100000100200300400000000000000000100000100200300400000100200300000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3976
#last_grid gridOrder313 runOrder313

namespace Order313
def rule := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 104, 109, 111, 112, 113, 114, 115, 120, 122, 123, 124, 125, 126]
def split : Second.Split 10 := ⟨3,1,5,4,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00c00d00e00f01000000000000000000100000100200300400000000000000000100000100200300400000100200300000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 104, 109, 111, 112, 113, 114, 115, 120, 122, 123, 124, 125, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 104, 109, 111, 112, 113, 114, 115, 120, 122, 123, 124, 125, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 3976 (start 21) gridOrder313 := runOrder313

theorem grid : Lift.gate 133 15 21 frame split 32648
    (Carrier.stop 133 schedule gridOrder313) = true := by decide +kernel

theorem entered : Lift.Entry rule 32648 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,34,33⟩ 132 21 32648
    (Carrier.stop 133 schedule gridOrder313) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32648 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32648 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 104, 109, 111, 112, 113, 114, 115, 120, 122, 123, 124, 125, 126]

theorem transferred : RawEntry witness split 32648 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32648 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32648 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32648) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32648+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32648) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32648 frame ∧
      Highway (fun i => orbit v (32648+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order313
