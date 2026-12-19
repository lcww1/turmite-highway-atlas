import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder352 142 0xb00000000000000000000000000100000000000100200300400500600000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000100000100000100000100000000000000100200300000000100000100200300000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 3425
#last_grid gridOrder352 runOrder352

namespace Order352
def rule := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 79, 81, 82, 86, 87, 88, 89, 91, 93, 95, 97, 98, 110, 122, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140]
def split : Second.Split 10 := ⟨4,3,10,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000000000000000000000000100000000000100200300400500600000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000100000100000100000100000000000000100200300000000100000100200300000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 79, 81, 82, 86, 87, 88, 89, 91, 93, 95, 97, 98, 110, 122, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 79, 81, 82, 86, 87, 88, 89, 91, 93, 95, 97, 98, 110, 122, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 3425 (start 12) gridOrder352 := runOrder352

theorem grid : Lift.gate 142 14 12 frame split 33071
    (Carrier.stop 142 schedule gridOrder352) = true := by decide +kernel

theorem entered : Lift.Entry rule 33071 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,36,34⟩ 141 12 33071
    (Carrier.stop 142 schedule gridOrder352) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33071 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33071 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 79, 81, 82, 86, 87, 88, 89, 91, 93, 95, 97, 98, 110, 122, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140]

theorem transferred : RawEntry witness split 33071 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33071 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33071 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33071) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33071+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33071) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33071 frame ∧
      Highway (fun i => orbit v (33071+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order352
