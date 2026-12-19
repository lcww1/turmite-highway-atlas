import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder225 213 0xb00c00d00e00000000000000100000000000100200000100200300400500600700000000000000000100200300000000100200000100200000100200300400000100000000000100200300400000100200300400000000100000000100200000000000000100200000000100000100000000000100200000000100000100000100000100200000100000000100000100200300000000000100000000000100200000000100000100200300000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 17702
#last_grid gridOrder225 runOrder225

namespace Order225
def rule := Lift.literal 212 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 198, 201, 202, 203, 205, 206, 207, 208]
def split : Second.Split 10 := ⟨5,6,5,2,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00c00d00e00000000000000100000000000100200000100200300400500600700000000000000000100200300000000100200000100200000100200300400000100000000000100200300400000100200300400000000100000000100200000000000000100200000000100000100000000000100200000000100000100000100000100200000100000000100000100200300000000000100000000000100200000000100000100200300000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 198, 201, 202, 203, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=212) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 198, 201, 202, 203, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 17702 (start 21) gridOrder225 := runOrder225

theorem grid : Lift.gate 213 20 21 frame split 87392
    (Carrier.stop 213 schedule gridOrder225) = true := by decide +kernel

theorem entered : Lift.Entry rule 87392 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,46,41⟩ 212 21 87392
    (Carrier.stop 213 schedule gridOrder225) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87392 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87392 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 198, 201, 202, 203, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 87392 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87392 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87392 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=87392) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87392+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=87392) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87392 frame ∧
      Highway (fun i => orbit v (87392+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order225
