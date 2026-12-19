import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder135 132 0xb00000100200000100000000100000100200300000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5482
#last_grid gridOrder135 runOrder135

namespace Order135
def rule := Lift.literal 131 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 122, 124, 125, 127, 130]
def split : Second.Split 10 := ⟨1,3,3,6,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00000100200000100000000100000100200300000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 122, 124, 125, 127, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 122, 124, 125, 127, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 5482 (start 21) gridOrder135 := runOrder135

theorem grid : Lift.gate 132 17 21 frame split 48578
    (Carrier.stop 132 schedule gridOrder135) = true := by decide +kernel

theorem entered : Lift.Entry rule 48578 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,41,41⟩ 131 21 48578
    (Carrier.stop 132 schedule gridOrder135) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48578 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48578 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 122, 124, 125, 127, 130]

theorem transferred : RawEntry witness split 48578 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48578 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48578 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48578) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48578+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48578) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48578 frame ∧
      Highway (fun i => orbit v (48578+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order135
