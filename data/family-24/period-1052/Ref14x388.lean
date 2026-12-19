import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x388 181 0xd00000100200300400500000100200300000100000000100000100200300400000000000100000000100000100200000000100000000100000100200300400000000100000000100000100200000100000100200300000000100200300400500600000100000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 3860
#last_grid gridRef14x388 runRef14x388

namespace Ref14x388
def rule := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 145, 146, 148, 149, 152, 154, 155, 157, 158, 159, 164, 166, 167, 169, 173, 179]
def split : Second.Split 12 := ⟨7,3,1,2,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000100200300400500000100200300000100000000100000100200300400000000000100000000100000100200000000100000000100000100200300400000000100000000100000100200000100000100200300000000100200300400500600000100000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 145, 146, 148, 149, 152, 154, 155, 157, 158, 159, 164, 166, 167, 169, 173, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 145, 146, 148, 149, 152, 154, 155, 157, 158, 159, 164, 166, 167, 169, 173, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 3860 (start 15) gridRef14x388 := runRef14x388

theorem grid : Lift.gate 181 13 15 frame split 39697
    (Carrier.stop 181 schedule gridRef14x388) = true := by decide +kernel

theorem entered : Lift.Entry rule 39697 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-21,32,40⟩ 180 15 39697
    (Carrier.stop 181 schedule gridRef14x388) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39697 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39697 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 145, 146, 148, 149, 152, 154, 155, 157, 158, 159, 164, 166, 167, 169, 173, 179]

theorem transferred : RawEntry witness split 39697 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39697 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39697 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39697) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39697+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39697) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39697 frame ∧
      Highway (fun i => orbit v (39697+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x388
