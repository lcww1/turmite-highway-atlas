import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder001 160 0xb00000000000000000000100000000000000100000100000000100000100200000000000100000000000000000000100200000100200300000100000100200300400500600700800900000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2233
#last_grid gridOrder001 runOrder001

namespace Order001
def rule := Lift.literal 159 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 122, 126, 129, 130, 131, 132, 133, 134, 136, 137, 138, 141, 143, 144, 146, 148, 149, 150, 151, 153, 154, 155, 156, 157, 158]
def split : Second.Split 10 := ⟨7,8,9,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xb00000000000000000000100000000000000100000100000000100000100200000000000100000000000000000000100200000100200300000100000100200300400500600700800900000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 122, 126, 129, 130, 131, 132, 133, 134, 136, 137, 138, 141, 143, 144, 146, 148, 149, 150, 151, 153, 154, 155, 156, 157, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=159) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 122, 126, 129, 130, 131, 132, 133, 134, 136, 137, 138, 141, 143, 144, 146, 148, 149, 150, 151, 153, 154, 155, 156, 157, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 2233 (start 11) gridOrder001 := runOrder001

theorem grid : Lift.gate 160 21 11 frame split 23140
    (Carrier.stop 160 schedule gridOrder001) = true := by decide +kernel

theorem entered : Lift.Entry rule 23140 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,29,32⟩ 159 11 23140
    (Carrier.stop 160 schedule gridOrder001) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23140 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23140 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 122, 126, 129, 130, 131, 132, 133, 134, 136, 137, 138, 141, 143, 144, 146, 148, 149, 150, 151, 153, 154, 155, 156, 157, 158]

theorem transferred : RawEntry witness split 23140 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23140 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23140 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23140) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23140+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23140) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23140 frame ∧
      Highway (fun i => orbit v (23140+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order001
