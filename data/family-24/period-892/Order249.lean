import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder249 131 0xb00000000000100000000100000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 5420
#last_grid gridOrder249 runOrder249

namespace Order249
def rule := Lift.literal 130 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 127, 128, 129]
def split : Second.Split 10 := ⟨5,4,3,2,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00000000000100000000100000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 127, 128, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=130) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 127, 128, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 5420 (start 16) gridOrder249 := runOrder249

theorem grid : Lift.gate 131 15 16 frame split 49206
    (Carrier.stop 131 schedule gridOrder249) = true := by decide +kernel

theorem entered : Lift.Entry rule 49206 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,41,40⟩ 130 16 49206
    (Carrier.stop 131 schedule gridOrder249) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49206 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49206 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 129 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 127, 128, 129]

theorem transferred : RawEntry witness split 49206 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49206 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49206 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=49206) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49206+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=49206) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49206 frame ∧
      Highway (fun i => orbit v (49206+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order249
