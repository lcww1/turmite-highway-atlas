import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder053 121 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00000000000000000000000100200000100200000100000100200000100000100000000000000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3436
#last_grid gridOrder053 runOrder053

namespace Order053
def rule := Lift.literal 120 [10, 22, 34, 46, 58, 71, 73, 74, 75, 76, 77, 78, 80, 82, 85, 87, 90, 93, 94, 95, 96, 97, 98, 99, 110]
def split : Second.Split 10 := ⟨0,4,9,7,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,20),.west⟩
def schedule := 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00000000000000000000000100200000100200000100000100200000100000100000000000000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[10, 22, 34, 46, 58, 71, 73, 74, 75, 76, 77, 78, 80, 82, 85, 87, 90, 93, 94, 95, 96, 97, 98, 99, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=120) (rs:=[10, 22, 34, 46, 58, 71, 73, 74, 75, 76, 77, 78, 80, 82, 85, 87, 90, 93, 94, 95, 96, 97, 98, 99, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 3436 (start 21) gridOrder053 := runOrder053

theorem grid : Lift.gate 121 15 21 frame split 29340
    (Carrier.stop 121 schedule gridOrder053) = true := by decide +kernel

theorem entered : Lift.Entry rule 29340 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-10,33,34⟩ 120 21 29340
    (Carrier.stop 121 schedule gridOrder053) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29340 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29340 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 71, 73, 74, 75, 76, 77, 78, 80, 82, 85, 87, 90, 93, 94, 95, 96, 97, 98, 99]

theorem transferred : RawEntry witness split 29340 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29340 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29340 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29340) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29340+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29340) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29340 frame ∧
      Highway (fun i => orbit v (29340+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order053
