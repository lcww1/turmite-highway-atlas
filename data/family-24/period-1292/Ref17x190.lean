import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x190 201 0x1000000000100000100000000000000100200300000000000000000100000000100200000100200300000100200000000000000100200000000000000100200000000100000000100000100000000000100200000000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100000000100200000100000000000000100200300400500600700800900a00b00c00d00e00f01001101200000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 29 "" 16384 3896
#last_grid gridRef17x190 runRef17x190

namespace Ref17x190
def rule := Lift.literal 200 [15, 32, 49, 66, 83, 102, 103, 104, 105, 107, 110, 111, 113, 124, 137, 138, 139, 142, 144, 145, 148, 149, 150, 152, 154, 155, 157, 158, 161, 162, 163, 164, 167, 168, 169, 170, 173, 177, 180, 181, 183, 184, 185, 186, 187, 191, 192, 193, 194, 196, 198, 199]
def split : Second.Split 15 := ⟨0,11,14,12,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,14),.west⟩
def schedule := 0x1000000000100000100000000000000100200300000000000000000100000000100200000100200300000100200000000000000100200000000000000100200000000100000000100000100000000000100200000000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100000000100200000100000000000000100200300400500600700800900a00b00c00d00e00f01001101200000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[15, 32, 49, 66, 83, 102, 103, 104, 105, 107, 110, 111, 113, 124, 137, 138, 139, 142, 144, 145, 148, 149, 150, 152, 154, 155, 157, 158, 161, 162, 163, 164, 167, 168, 169, 170, 173, 177, 180, 181, 183, 184, 185, 186, 187, 191, 192, 193, 194, 196, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=200) (rs:=[15, 32, 49, 66, 83, 102, 103, 104, 105, 107, 110, 111, 113, 124, 137, 138, 139, 142, 144, 145, 148, 149, 150, 152, 154, 155, 157, 158, 161, 162, 163, 164, 167, 168, 169, 170, 173, 177, 180, 181, 183, 184, 185, 186, 187, 191, 192, 193, 194, 196, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 3896 (start 29) gridRef17x190 := runRef17x190

theorem grid : Lift.gate 201 18 29 frame split 56700
    (Carrier.stop 201 schedule gridRef17x190) = true := by decide +kernel

theorem entered : Lift.Entry rule 56700 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-18,40,39⟩ 200 29 56700
    (Carrier.stop 201 schedule gridRef17x190) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56700 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56700 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [15, 32, 49, 66, 83, 102, 103, 104, 105, 107, 110, 111, 113, 124, 137, 138, 139, 142, 144, 145, 148, 149, 150, 152, 154, 155, 157, 158, 161, 162, 163, 164, 167, 168, 169, 170, 173, 177, 180, 181, 183, 184, 185, 186, 187, 191, 192, 193, 194, 196, 198, 199]

theorem transferred : RawEntry witness split 56700 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56700 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56700 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=56700) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56700+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=56700) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56700 frame ∧
      Highway (fun i => orbit v (56700+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x190
