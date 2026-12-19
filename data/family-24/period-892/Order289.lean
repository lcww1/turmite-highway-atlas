import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder289 155 0xb00000100200000000100000100200000100000000100000100200000000000100000000100200000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 9292
#last_grid gridOrder289 runOrder289

namespace Order289
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 153]
def split : Second.Split 10 := ⟨2,8,3,5,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00000100200000000100000100200000100000000100000100200000000000100000000100200000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 9292 (start 22) gridOrder289 := runOrder289

theorem grid : Lift.gate 155 17 22 frame split 62286
    (Carrier.stop 155 schedule gridOrder289) = true := by decide +kernel

theorem entered : Lift.Entry rule 62286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,42,43⟩ 154 22 62286
    (Carrier.stop 155 schedule gridOrder289) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62286 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 153]

theorem transferred : RawEntry witness split 62286 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62286 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62286+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62286 frame ∧
      Highway (fun i => orbit v (62286+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order289
