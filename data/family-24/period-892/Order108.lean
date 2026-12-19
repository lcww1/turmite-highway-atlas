import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder108 156 0xb00000000000000000000100200300400500600700000000100200300400500600000100200000000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2989
#last_grid gridOrder108 runOrder108

namespace Order108
def rule := Lift.literal 155 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 128, 129, 130, 133, 140, 141, 149, 150, 151, 152, 153, 154]
def split : Second.Split 10 := ⟨1,0,9,6,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-12),.east⟩
def schedule := 0xb00000000000000000000100200300400500600700000000100200300400500600000100200000000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 128, 129, 130, 133, 140, 141, 149, 150, 151, 152, 153, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=155) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 128, 129, 130, 133, 140, 141, 149, 150, 151, 152, 153, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 2989 (start 11) gridOrder108 := runOrder108

theorem grid : Lift.gate 156 15 11 frame split 28096
    (Carrier.stop 156 schedule gridOrder108) = true := by decide +kernel

theorem entered : Lift.Entry rule 28096 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,33,31⟩ 155 11 28096
    (Carrier.stop 156 schedule gridOrder108) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28096 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28096 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 128, 129, 130, 133, 140, 141, 149, 150, 151, 152, 153, 154]

theorem transferred : RawEntry witness split 28096 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28096 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28096 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28096) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28096+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28096) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28096 frame ∧
      Highway (fun i => orbit v (28096+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order108
