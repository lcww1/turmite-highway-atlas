import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder040 139 0xb00c00000100000000000000000100000100000100000100000100000000100200000000000100000000000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 5677
#last_grid gridOrder040 runOrder040

namespace Order040
def rule := Lift.literal 138 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 111, 112, 114, 115, 116, 119, 120, 122, 124, 126, 128, 130, 131, 132, 133, 134, 136]
def split : Second.Split 10 := ⟨0,3,7,7,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-12),.east⟩
def schedule := 0xb00c00000100000000000000000100000100000100000100000100000000100200000000000100000000000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 111, 112, 114, 115, 116, 119, 120, 122, 124, 126, 128, 130, 131, 132, 133, 134, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 111, 112, 114, 115, 116, 119, 120, 122, 124, 126, 128, 130, 131, 132, 133, 134, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 5677 (start 18) gridOrder040 := runOrder040

theorem grid : Lift.gate 139 16 18 frame split 50380
    (Carrier.stop 139 schedule gridOrder040) = true := by decide +kernel

theorem entered : Lift.Entry rule 50380 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-16,44,36⟩ 138 18 50380
    (Carrier.stop 139 schedule gridOrder040) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50380 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50380 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 136 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 111, 112, 114, 115, 116, 119, 120, 122, 124, 126, 128, 130, 131, 132, 133, 134, 136]

theorem transferred : RawEntry witness split 50380 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50380 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50380 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50380) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50380+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50380) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50380 frame ∧
      Highway (fun i => orbit v (50380+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order040
