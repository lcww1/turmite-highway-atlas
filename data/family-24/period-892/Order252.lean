import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder252 130 0xb00c00000000100000000100000000000000100200300000000000000000100000100000000000100200000000100000100000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2249
#last_grid gridOrder252 runOrder252

namespace Order252
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 104, 105, 106, 108, 110, 111, 112, 113, 114, 118, 119, 120, 121, 123, 124, 126, 127]
def split : Second.Split 10 := ⟨2,4,10,5,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000000100000000100000000000000100200300000000000000000100000100000000000100200000000100000100000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 104, 105, 106, 108, 110, 111, 112, 113, 114, 118, 119, 120, 121, 123, 124, 126, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 104, 105, 106, 108, 110, 111, 112, 113, 114, 118, 119, 120, 121, 123, 124, 126, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 2249 (start 12) gridOrder252 := runOrder252

theorem grid : Lift.gate 130 13 12 frame split 19959
    (Carrier.stop 130 schedule gridOrder252) = true := by decide +kernel

theorem entered : Lift.Entry rule 19959 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,23,27⟩ 129 12 19959
    (Carrier.stop 130 schedule gridOrder252) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19959 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19959 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 104, 105, 106, 108, 110, 111, 112, 113, 114, 118, 119, 120, 121, 123, 124, 126, 127]

theorem transferred : RawEntry witness split 19959 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19959 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19959 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19959) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19959+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19959) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19959 frame ∧
      Highway (fun i => orbit v (19959+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order252
