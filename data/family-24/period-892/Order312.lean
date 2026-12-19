import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder312 165 0xb00000000100200000100200300000100200000100000000000100200300000100200300400500000100200000100200000000000100000100200000000000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 6688
#last_grid gridOrder312 runOrder312

namespace Order312
def rule := Lift.literal 164 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 130, 131, 132, 135, 138, 144, 148, 149, 150, 152, 155, 159, 162, 163]
def split : Second.Split 10 := ⟨4,7,6,3,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000000100200000100200300000100200000100000000000100200300000100200300400500000100200000100200000000000100000100200000000000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 130, 131, 132, 135, 138, 144, 148, 149, 150, 152, 155, 159, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=164) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 130, 131, 132, 135, 138, 144, 148, 149, 150, 152, 155, 159, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 6688 (start 23) gridOrder312 := runOrder312

theorem grid : Lift.gate 165 13 23 frame split 43725
    (Carrier.stop 165 schedule gridOrder312) = true := by decide +kernel

theorem entered : Lift.Entry rule 43725 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,36,35⟩ 164 23 43725
    (Carrier.stop 165 schedule gridOrder312) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43725 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43725 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 130, 131, 132, 135, 138, 144, 148, 149, 150, 152, 155, 159, 162, 163]

theorem transferred : RawEntry witness split 43725 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43725 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43725 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=43725) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43725+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=43725) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43725 frame ∧
      Highway (fun i => orbit v (43725+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order312
