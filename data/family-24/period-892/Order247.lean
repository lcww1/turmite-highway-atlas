import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder247 217 0xb00c00d00000000000100200000000100200300400000100200000100200300400500600700800000000000000000100200300000000100200000100200000100200300400000100000000000100200300400000100200300400000000100000000100200000000000000100200000000100000100000000000100200000000100000100000100000100200000100000000100000100200300000000000100000000000100200000000100000100200300000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 21518
#last_grid gridOrder247 runOrder247

namespace Order247
def rule := Lift.literal 216 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 199, 202, 207, 208, 211, 212, 213]
def split : Second.Split 10 := ⟨5,4,5,2,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00c00d00000000000100200000000100200300400000100200000100200300400500600700800000000000000000100200300000000100200000100200000100200300400000100000000000100200300400000100200300400000000100000000100200000000000000100200000000100000100000000000100200000000100000100000100000100200000100000000100000100200300000000000100000000000100200000000100000100200300000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 199, 202, 207, 208, 211, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=216) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 199, 202, 207, 208, 211, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 21518 (start 21) gridOrder247 := runOrder247

theorem grid : Lift.gate 217 18 21 frame split 101560
    (Carrier.stop 217 schedule gridOrder247) = true := by decide +kernel

theorem entered : Lift.Entry rule 101560 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,49,43⟩ 216 21 101560
    (Carrier.stop 217 schedule gridOrder247) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101560 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101560 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 199, 202, 207, 208, 211, 212, 213]

theorem transferred : RawEntry witness split 101560 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101560 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101560 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=101560) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101560+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=101560) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101560 frame ∧
      Highway (fun i => orbit v (101560+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order247
