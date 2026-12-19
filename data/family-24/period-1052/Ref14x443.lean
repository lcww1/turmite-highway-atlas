import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x443 200 0xd00e00f00000100000100200000000000000000100000100200000000000000000100000000000000100000000000100000100200300400500000100200000000100200300000100200000000000000000100000100200300400500000000100000000100000100200000100000100200300000000100200300400500600000100000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 5706
#last_grid gridRef14x443 runRef14x443

namespace Ref14x443
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 144, 146, 147, 148, 149, 150, 153, 157, 158, 161, 167, 169, 170, 171, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 187, 188, 189, 190, 191, 194, 196]
def split : Second.Split 12 := ⟨3,1,1,6,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xd00e00f00000100000100200000000000000000100000100200000000000000000100000000000000100000000000100000100200300400500000100200000000100200300000100200000000000000000100000100200300400500000000100000000100000100200000100000100200300000000100200300400500600000100000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 144, 146, 147, 148, 149, 150, 153, 157, 158, 161, 167, 169, 170, 171, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 187, 188, 189, 190, 191, 194, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 144, 146, 147, 148, 149, 150, 153, 157, 158, 161, 167, 169, 170, 171, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 187, 188, 189, 190, 191, 194, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5706 (start 17) gridRef14x443 := runRef14x443

theorem grid : Lift.gate 200 13 17 frame split 54133
    (Carrier.stop 200 schedule gridRef14x443) = true := by decide +kernel

theorem entered : Lift.Entry rule 54133 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-23,37,42⟩ 199 17 54133
    (Carrier.stop 200 schedule gridRef14x443) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54133 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54133 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 144, 146, 147, 148, 149, 150, 153, 157, 158, 161, 167, 169, 170, 171, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 187, 188, 189, 190, 191, 194, 196]

theorem transferred : RawEntry witness split 54133 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54133 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54133 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=54133) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54133+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=54133) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54133 frame ∧
      Highway (fun i => orbit v (54133+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x443
