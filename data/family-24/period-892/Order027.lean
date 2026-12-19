import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder027 139 0xb00000000100200000000000100200000000000100200300000000000000100000100200000100000000000100200000000000000100000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 3497
#last_grid gridOrder027 runOrder027

namespace Order027
def rule := Lift.literal 138 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 132, 133, 136, 137]
def split : Second.Split 10 := ⟨0,2,5,7,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000000100200000000000100200000000000100200300000000000000100000100200000100000000000100200000000000000100000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 132, 133, 136, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 132, 133, 136, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 3497 (start 20) gridOrder027 := runOrder027

theorem grid : Lift.gate 139 15 20 frame split 28006
    (Carrier.stop 139 schedule gridOrder027) = true := by decide +kernel

theorem entered : Lift.Entry rule 28006 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,31,32⟩ 138 20 28006
    (Carrier.stop 139 schedule gridOrder027) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28006 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28006 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 132, 133, 136, 137]

theorem transferred : RawEntry witness split 28006 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28006 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28006 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28006) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28006+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28006) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28006 frame ∧
      Highway (fun i => orbit v (28006+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order027
