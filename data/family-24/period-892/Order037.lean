import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder037 153 0xb00c00d00e00f00000100000100000100000000000000000100000000000100000100200300400500000000000100200000000000100000000000000100200000100000000000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4580
#last_grid gridOrder037 runOrder037

namespace Order037
def rule := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 107, 108, 110, 113, 114, 115, 116, 118, 119, 120, 123, 124, 125, 131, 133, 134, 135, 137, 138, 139, 140, 141, 143, 145, 147]
def split : Second.Split 10 := ⟨7,5,6,0,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00c00d00e00f00000100000100000100000000000000000100000000000100000100200300400500000000000100200000000000100000000000000100200000100000000000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 107, 108, 110, 113, 114, 115, 116, 118, 119, 120, 123, 124, 125, 131, 133, 134, 135, 137, 138, 139, 140, 141, 143, 145, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=152) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 107, 108, 110, 113, 114, 115, 116, 118, 119, 120, 123, 124, 125, 131, 133, 134, 135, 137, 138, 139, 140, 141, 143, 145, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 4580 (start 21) gridOrder037 := runOrder037

theorem grid : Lift.gate 153 13 21 frame split 31101
    (Carrier.stop 153 schedule gridOrder037) = true := by decide +kernel

theorem entered : Lift.Entry rule 31101 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,34,33⟩ 152 21 31101
    (Carrier.stop 153 schedule gridOrder037) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31101 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31101 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 107, 108, 110, 113, 114, 115, 116, 118, 119, 120, 123, 124, 125, 131, 133, 134, 135, 137, 138, 139, 140, 141, 143, 145, 147]

theorem transferred : RawEntry witness split 31101 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31101 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31101 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=31101) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31101+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=31101) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31101 frame ∧
      Highway (fun i => orbit v (31101+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order037
