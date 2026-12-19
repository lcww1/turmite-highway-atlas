import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder256 195 0xb00c00d00e00f01000000100200000100200300400000100000100200300000000100000100000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5186
#last_grid gridOrder256 runOrder256

namespace Order256
def rule := Lift.literal 194 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 178, 180, 185, 188]
def split : Second.Split 10 := ⟨5,3,7,2,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00d00e00f01000000100200000100200300400000100000100200300000000100000100000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 178, 180, 185, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=194) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 178, 180, 185, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 5186 (start 21) gridOrder256 := runOrder256

theorem grid : Lift.gate 195 13 21 frame split 35657
    (Carrier.stop 195 schedule gridOrder256) = true := by decide +kernel

theorem entered : Lift.Entry rule 35657 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,32,36⟩ 194 21 35657
    (Carrier.stop 195 schedule gridOrder256) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35657 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35657 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 178, 180, 185, 188]

theorem transferred : RawEntry witness split 35657 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35657 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35657 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35657) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35657+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35657) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35657 frame ∧
      Highway (fun i => orbit v (35657+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order256
