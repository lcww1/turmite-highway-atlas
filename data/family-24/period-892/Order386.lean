import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder386 190 0xb00000000000100000000100200000000000100200000100200300400000000000100000000000000000000000100000100000000100200300400500600700800000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100000000100000100000000100200300000000100000100000100200300000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 3394
#last_grid gridOrder386 runOrder386

namespace Order386
def rule := Lift.literal 189 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 155, 156, 158, 160, 161, 162, 163, 164, 165, 166, 168, 169, 170, 175, 178, 179, 180, 183, 184, 186, 187, 188]
def split : Second.Split 10 := ⟨3,8,1,4,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00000000000100000000100200000000000100200000100200300400000000000100000000000000000000000100000100000000100200300400500600700800000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100000000100000100000000100200300000000100000100000100200300000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 155, 156, 158, 160, 161, 162, 163, 164, 165, 166, 168, 169, 170, 175, 178, 179, 180, 183, 184, 186, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 155, 156, 158, 160, 161, 162, 163, 164, 165, 166, 168, 169, 170, 175, 178, 179, 180, 183, 184, 186, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 3394 (start 11) gridOrder386 := runOrder386

theorem grid : Lift.gate 190 20 11 frame split 28702
    (Carrier.stop 190 schedule gridOrder386) = true := by decide +kernel

theorem entered : Lift.Entry rule 28702 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,30,31⟩ 189 11 28702
    (Carrier.stop 190 schedule gridOrder386) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28702 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28702 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 155, 156, 158, 160, 161, 162, 163, 164, 165, 166, 168, 169, 170, 175, 178, 179, 180, 183, 184, 186, 187, 188]

theorem transferred : RawEntry witness split 28702 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28702 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28702 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28702) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28702+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28702) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28702 frame ∧
      Highway (fun i => orbit v (28702+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order386
