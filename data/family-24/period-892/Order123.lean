import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder123 175 0xb00c00d00000000100000100200300000100200000000000000100000000000100000000000000000100200300000000000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 6350
#last_grid gridOrder123 runOrder123

namespace Order123
def rule := Lift.literal 174 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 148, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 164, 168, 170, 171]
def split : Second.Split 10 := ⟨6,6,8,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xb00c00d00000000100000100200300000100200000000000000100000000000100000000000000000100200300000000000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 148, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 164, 168, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 148, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 164, 168, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 6350 (start 13) gridOrder123 := runOrder123

theorem grid : Lift.gate 175 18 13 frame split 46005
    (Carrier.stop 175 schedule gridOrder123) = true := by decide +kernel

theorem entered : Lift.Entry rule 46005 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-22,33,46⟩ 174 13 46005
    (Carrier.stop 175 schedule gridOrder123) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46005 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46005 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 148, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 164, 168, 170, 171]

theorem transferred : RawEntry witness split 46005 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46005 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46005 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=46005) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46005+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=46005) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46005 frame ∧
      Highway (fun i => orbit v (46005+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order123
