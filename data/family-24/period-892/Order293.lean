import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder293 169 0xb00c00d00000000100000000100200000100000000000000100000100200300000100000000000000100200000100000100200300400000000000100000000000000100200300000100000000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 9654
#last_grid gridOrder293 runOrder293

namespace Order293
def rule := Lift.literal 168 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 119, 121, 125, 126, 127, 128, 130, 131, 132, 137, 139, 142, 143, 144, 145, 147, 151, 153, 154, 155, 156, 158, 161, 162, 164, 165]
def split : Second.Split 10 := ⟨5,0,3,2,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xb00c00d00000000100000000100200000100000000000000100000100200300000100000000000000100200000100000100200300400000000000100000000000000100200300000100000000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 119, 121, 125, 126, 127, 128, 130, 131, 132, 137, 139, 142, 143, 144, 145, 147, 151, 153, 154, 155, 156, 158, 161, 162, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=168) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 119, 121, 125, 126, 127, 128, 130, 131, 132, 137, 139, 142, 143, 144, 145, 147, 151, 153, 154, 155, 156, 158, 161, 162, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 9654 (start 20) gridOrder293 := runOrder293

theorem grid : Lift.gate 169 16 20 frame split 73474
    (Carrier.stop 169 schedule gridOrder293) = true := by decide +kernel

theorem entered : Lift.Entry rule 73474 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,45,46⟩ 168 20 73474
    (Carrier.stop 169 schedule gridOrder293) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73474 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73474 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 119, 121, 125, 126, 127, 128, 130, 131, 132, 137, 139, 142, 143, 144, 145, 147, 151, 153, 154, 155, 156, 158, 161, 162, 164, 165]

theorem transferred : RawEntry witness split 73474 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73474 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73474 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=73474) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73474+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=73474) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73474 frame ∧
      Highway (fun i => orbit v (73474+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order293
