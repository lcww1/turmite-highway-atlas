import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder114 173 0xb00c00d00000100200300400500600000100000100000000100200300000100200300400000100000000000100000100200300000000100200300400500000100200000100200000000000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 7958
#last_grid gridOrder114 runOrder114

namespace Order114
def rule := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 138, 142, 144, 145, 146, 148, 153, 157, 158, 160, 162, 169]
def split : Second.Split 10 := ⟨6,7,6,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00d00000100200300400500600000100000100000000100200300000100200300400000100000000000100000100200300000000100200300400500000100200000100200000000000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 138, 142, 144, 145, 146, 148, 153, 157, 158, 160, 162, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 138, 142, 144, 145, 146, 148, 153, 157, 158, 160, 162, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 7958 (start 21) gridOrder114 := runOrder114

theorem grid : Lift.gate 173 15 21 frame split 50177
    (Carrier.stop 173 schedule gridOrder114) = true := by decide +kernel

theorem entered : Lift.Entry rule 50177 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,36,39⟩ 172 21 50177
    (Carrier.stop 173 schedule gridOrder114) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50177 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50177 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 138, 142, 144, 145, 146, 148, 153, 157, 158, 160, 162, 169]

theorem transferred : RawEntry witness split 50177 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50177 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50177 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50177) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50177+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50177) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50177 frame ∧
      Highway (fun i => orbit v (50177+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order114
