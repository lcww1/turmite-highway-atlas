import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder351 128 0xb00c00d00000100000100200300400000000000100000000100000000100000100000000100000000000000100200000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 3097
#last_grid gridOrder351 runOrder351

namespace Order351
def rule := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 99, 100, 101, 102, 104, 105, 107, 109, 110, 112, 113, 115, 116, 117, 122, 124]
def split : Second.Split 10 := ⟨3,4,10,4,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00000100000100200300400000000000100000000100000000100000100000000100000000000000100200000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 99, 100, 101, 102, 104, 105, 107, 109, 110, 112, 113, 115, 116, 117, 122, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=127) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 99, 100, 101, 102, 104, 105, 107, 109, 110, 112, 113, 115, 116, 117, 122, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 3097 (start 13) gridOrder351 := runOrder351

theorem grid : Lift.gate 128 15 13 frame split 28235
    (Carrier.stop 128 schedule gridOrder351) = true := by decide +kernel

theorem entered : Lift.Entry rule 28235 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-20,30,33⟩ 127 13 28235
    (Carrier.stop 128 schedule gridOrder351) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28235 ≤ 127 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28235 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 99, 100, 101, 102, 104, 105, 107, 109, 110, 112, 113, 115, 116, 117, 122, 124]

theorem transferred : RawEntry witness split 28235 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28235 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28235 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28235) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28235+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28235) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 127 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28235 frame ∧
      Highway (fun i => orbit v (28235+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=127) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order351
