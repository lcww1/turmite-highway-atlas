import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder152 192 0xb00000000000100000100200000000000100000000100000100000000100000000100200300000000100000000000100200300000100000100200000000000100200300000000100000000100200000100200300000100200300000000000000000100200000000100000000100200300400500600700800900000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 4533
#last_grid gridOrder152 runOrder152

namespace Order152
def rule := Lift.literal 191 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 123, 124, 127, 128, 129, 130, 131, 135, 139, 142, 143, 145, 146, 150, 151, 152, 155, 157, 161, 162, 163, 165, 166, 170, 171, 173, 174, 176, 178, 179, 181, 182, 183, 186, 188, 189, 190]
def split : Second.Split 10 := ⟨1,4,9,6,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xb00000000000100000100200000000000100000000100000100000000100000000100200300000000100000000000100200300000100000100200000000000100200300000000100000000100200000100200300000100200300000000000000000100200000000100000000100200300400500600700800900000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 123, 124, 127, 128, 129, 130, 131, 135, 139, 142, 143, 145, 146, 150, 151, 152, 155, 157, 161, 162, 163, 165, 166, 170, 171, 173, 174, 176, 178, 179, 181, 182, 183, 186, 188, 189, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=191) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 123, 124, 127, 128, 129, 130, 131, 135, 139, 142, 143, 145, 146, 150, 151, 152, 155, 157, 161, 162, 163, 165, 166, 170, 171, 173, 174, 176, 178, 179, 181, 182, 183, 186, 188, 189, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 4533 (start 11) gridOrder152 := runOrder152

theorem grid : Lift.gate 192 17 11 frame split 36140
    (Carrier.stop 192 schedule gridOrder152) = true := by decide +kernel

theorem entered : Lift.Entry rule 36140 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,32,32⟩ 191 11 36140
    (Carrier.stop 192 schedule gridOrder152) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36140 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36140 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 190 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 123, 124, 127, 128, 129, 130, 131, 135, 139, 142, 143, 145, 146, 150, 151, 152, 155, 157, 161, 162, 163, 165, 166, 170, 171, 173, 174, 176, 178, 179, 181, 182, 183, 186, 188, 189, 190]

theorem transferred : RawEntry witness split 36140 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36140 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36140 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36140) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36140+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36140) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36140 frame ∧
      Highway (fun i => orbit v (36140+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order152
