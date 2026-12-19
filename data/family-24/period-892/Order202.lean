import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder202 157 0xb00000100000100000000100200300000100000100200300000000100000000100200000000100000100000100200300400000100000100000100200300400500600700800000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 36 "" 16384 8732
#last_grid gridOrder202 runOrder202

namespace Order202
def rule := Lift.literal 156 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 139, 140, 144, 146, 150, 151, 153, 155]
def split : Second.Split 10 := ⟨5,8,6,2,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xb00000100000100000000100200300000100000100200300000000100000000100200000000100000100000100200300400000100000100000100200300400500600700800000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 139, 140, 144, 146, 150, 151, 153, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 139, 140, 144, 146, 150, 151, 153, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 8732 (start 36) gridOrder202 := runOrder202

theorem grid : Lift.gate 157 27 36 frame split 78106
    (Carrier.stop 157 schedule gridOrder202) = true := by decide +kernel

theorem entered : Lift.Entry rule 78106 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-32,-22,54,43⟩ 156 36 78106
    (Carrier.stop 157 schedule gridOrder202) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78106 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78106 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 139, 140, 144, 146, 150, 151, 153, 155]

theorem transferred : RawEntry witness split 78106 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78106 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78106 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=78106) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78106+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=78106) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78106 frame ∧
      Highway (fun i => orbit v (78106+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order202
