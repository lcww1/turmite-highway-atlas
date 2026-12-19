import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x689 234 0xd00e00f01001101201301401501601701800000100000100000100200000100200300400000100200000000100200300400000000000100000000000100000100200300000100200000000100000100200000100000100200000000100200300400500600000000000100000000000100200000100200000100000100200300400500000000000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 8922
#last_grid gridRef14x689 runRef14x689

namespace Ref14x689
def rule := Lift.literal 233 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 173, 174, 177, 179, 182, 184, 185, 188, 192, 194, 195, 196, 198, 199, 200, 205, 206, 209, 214, 217, 219, 221]
def split : Second.Split 12 := ⟨5,1,12,4,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01001101201301401501601701800000100000100000100200000100200300400000100200000000100200300400000000000100000000000100000100200300000100200000000100000100200000100000100200000000100200300400500600000000000100000000000100200000100200000100000100200300400500000000000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 173, 174, 177, 179, 182, 184, 185, 188, 192, 194, 195, 196, 198, 199, 200, 205, 206, 209, 214, 217, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=233) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 173, 174, 177, 179, 182, 184, 185, 188, 192, 194, 195, 196, 198, 199, 200, 205, 206, 209, 214, 217, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 8922 (start 20) gridRef14x689 := runRef14x689

theorem grid : Lift.gate 234 13 20 frame split 75681
    (Carrier.stop 234 schedule gridRef14x689) = true := by decide +kernel

theorem entered : Lift.Entry rule 75681 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,40,50⟩ 233 20 75681
    (Carrier.stop 234 schedule gridRef14x689) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75681 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75681 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 173, 174, 177, 179, 182, 184, 185, 188, 192, 194, 195, 196, 198, 199, 200, 205, 206, 209, 214, 217, 219, 221]

theorem transferred : RawEntry witness split 75681 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75681 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75681 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75681) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75681+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75681) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75681 frame ∧
      Highway (fun i => orbit v (75681+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x689
