import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder003 122 0xb00c00d00000100000000100000000100000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 3594
#last_grid gridOrder003 runOrder003

namespace Order003
def rule := Lift.literal 121 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 112, 113, 115, 116, 118]
def split : Second.Split 10 := ⟨0,0,3,7,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00c00d00000100000000100000000100000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 122 schedule :=
  Lift.checked (k:=121) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 112, 113, 115, 116, 118]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=121) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 112, 113, 115, 116, 118]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 122 schedule 3594 (start 16) gridOrder003 := runOrder003

theorem grid : Lift.gate 122 15 16 frame split 35834
    (Carrier.stop 122 schedule gridOrder003) = true := by decide +kernel

theorem entered : Lift.Entry rule 35834 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-14,36,34⟩ 121 16 35834
    (Carrier.stop 122 schedule gridOrder003) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35834 ≤ 121 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35834 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 118 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 112, 113, 115, 116, 118]

theorem transferred : RawEntry witness split 35834 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35834 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35834 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35834) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35834+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35834) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 121 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35834 frame ∧
      Highway (fun i => orbit v (35834+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=121) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order003
