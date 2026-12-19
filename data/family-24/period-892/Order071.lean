import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder071 162 0xb00000000000000100000000000100200300000000000100000100000000100000000000100200300400000100000100200000000000100200300000000000000100000100200000100000000000100200000000000000100000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 7434
#last_grid gridOrder071 runOrder071

namespace Order071
def rule := Lift.literal 161 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 133, 138, 139, 140, 142, 143, 145, 147, 148, 149, 153, 154, 155, 157, 158, 159, 160]
def split : Second.Split 10 := ⟨0,6,5,7,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,18),.west⟩
def schedule := 0xb00000000000000100000000000100200300000000000100000100000000100000000000100200300400000100000100200000000000100200300000000000000100000100200000100000000000100200000000000000100000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 133, 138, 139, 140, 142, 143, 145, 147, 148, 149, 153, 154, 155, 157, 158, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 133, 138, 139, 140, 142, 143, 145, 147, 148, 149, 153, 154, 155, 157, 158, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 7434 (start 23) gridOrder071 := runOrder071

theorem grid : Lift.gate 162 15 23 frame split 50248
    (Carrier.stop 162 schedule gridOrder071) = true := by decide +kernel

theorem entered : Lift.Entry rule 50248 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,40,40⟩ 161 23 50248
    (Carrier.stop 162 schedule gridOrder071) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50248 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50248 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 104, 105, 106, 107, 110, 111, 112, 114, 117, 119, 120, 121, 122, 126, 127, 128, 131, 133, 138, 139, 140, 142, 143, 145, 147, 148, 149, 153, 154, 155, 157, 158, 159, 160]

theorem transferred : RawEntry witness split 50248 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50248 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50248 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50248) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50248+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50248) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50248 frame ∧
      Highway (fun i => orbit v (50248+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order071
