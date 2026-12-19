import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder373 130 0xb00000000100000000000000000000000100200300000100000000000000000000100200000100200000000000100200300000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2133
#last_grid gridOrder373 runOrder373

namespace Order373
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 100, 101, 102, 105, 108, 109, 110, 111, 112, 113, 115, 119, 120, 121, 122, 123, 124, 125, 127, 128]
def split : Second.Split 10 := ⟨3,6,10,4,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000000100000000000000000000000100200300000100000000000000000000100200000100200000000000100200300000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 100, 101, 102, 105, 108, 109, 110, 111, 112, 113, 115, 119, 120, 121, 122, 123, 124, 125, 127, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 100, 101, 102, 105, 108, 109, 110, 111, 112, 113, 115, 119, 120, 121, 122, 123, 124, 125, 127, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 2133 (start 11) gridOrder373 := runOrder373

theorem grid : Lift.gate 130 13 11 frame split 20019
    (Carrier.stop 130 schedule gridOrder373) = true := by decide +kernel

theorem entered : Lift.Entry rule 20019 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,29⟩ 129 11 20019
    (Carrier.stop 130 schedule gridOrder373) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20019 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20019 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 100, 101, 102, 105, 108, 109, 110, 111, 112, 113, 115, 119, 120, 121, 122, 123, 124, 125, 127, 128]

theorem transferred : RawEntry witness split 20019 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20019 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20019 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20019) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20019+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20019) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20019 frame ∧
      Highway (fun i => orbit v (20019+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order373
