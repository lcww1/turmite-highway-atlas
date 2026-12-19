import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder257 190 0xb00000100200300000100000000000100000000000100000000100000100000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 5439
#last_grid gridOrder257 runOrder257

namespace Order257
def rule := Lift.literal 189 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 176, 177, 178, 180, 181, 182, 184, 188]
def split : Second.Split 10 := ⟨2,5,4,5,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100200300000100000000000100000000000100000000100000100000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 176, 177, 178, 180, 181, 182, 184, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 176, 177, 178, 180, 181, 182, 184, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 5439 (start 27) gridOrder257 := runOrder257

theorem grid : Lift.gate 190 13 27 frame split 39891
    (Carrier.stop 190 schedule gridOrder257) = true := by decide +kernel

theorem entered : Lift.Entry rule 39891 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-16,38,35⟩ 189 27 39891
    (Carrier.stop 190 schedule gridOrder257) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39891 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39891 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 171, 173, 174, 176, 177, 178, 180, 181, 182, 184, 188]

theorem transferred : RawEntry witness split 39891 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39891 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39891 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39891) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39891+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39891) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39891 frame ∧
      Highway (fun i => orbit v (39891+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order257
