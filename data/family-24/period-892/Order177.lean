import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder177 167 0xb00000000000000000000000000000100000000000000000100200300400500000100200000100200000100000000100000100200300000000000000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000000100000100200300400000100200300400500600700800000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 7611
#last_grid gridOrder177 runOrder177

namespace Order177
def rule := Lift.literal 166 [10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 127, 128, 129, 130, 134, 136, 137, 139, 142, 145, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164, 165]
def split : Second.Split 10 := ⟨6,1,9,1,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(37,42),.north⟩
def schedule := 0xb00000000000000000000000000000100000000000000000100200300400500000100200000100200000100000000100000100200300000000000000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000000100000100200300400000100200300400500600700800000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 127, 128, 129, 130, 134, 136, 137, 139, 142, 145, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=166) (rs:=[10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 127, 128, 129, 130, 134, 136, 137, 139, 142, 145, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 7611 (start 17) gridOrder177 := runOrder177

theorem grid : Lift.gate 167 18 17 frame split 76797
    (Carrier.stop 167 schedule gridOrder177) = true := by decide +kernel

theorem entered : Lift.Entry rule 76797 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-7,55,56⟩ 166 17 76797
    (Carrier.stop 167 schedule gridOrder177) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76797 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76797 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [10, 22, 34, 46, 58, 70, 71, 73, 79, 88, 93, 95, 96, 97, 98, 110, 122, 126, 127, 128, 129, 130, 134, 136, 137, 139, 142, 145, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164, 165]

theorem transferred : RawEntry witness split 76797 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76797 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76797 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=76797) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76797+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=76797) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76797 frame ∧
      Highway (fun i => orbit v (76797+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order177
