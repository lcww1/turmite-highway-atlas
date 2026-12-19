import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder112 167 0xb00c00d00e00f01001101200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 5576
#last_grid gridOrder112 runOrder112

namespace Order112
def rule := Lift.literal 166 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨6,7,8,1,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xb00c00d00e00f01001101200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 5576 (start 13) gridOrder112 := runOrder112

theorem grid : Lift.gate 167 13 13 frame split 38753
    (Carrier.stop 167 schedule gridOrder112) = true := by decide +kernel

theorem entered : Lift.Entry rule 38753 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,26,41⟩ 166 13 38753
    (Carrier.stop 167 schedule gridOrder112) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38753 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38753 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99]

theorem transferred : RawEntry witness split 38753 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38753 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38753 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38753) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38753+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38753) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38753 frame ∧
      Highway (fun i => orbit v (38753+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order112
