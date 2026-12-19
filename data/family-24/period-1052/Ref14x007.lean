import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x007 191 0xd00e00f01000000100200300400000100200300000100200000100000000100200300000100000000100200000100200000000100000100000100200300400500000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 3812
#last_grid gridRef14x007 runRef14x007

namespace Ref14x007
def rule := Lift.literal 190 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 164, 165, 167, 171, 172, 174, 177, 181, 186]
def split : Second.Split 12 := ⟨9,10,5,0,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f01000000100200300400000100200300000100200000100000000100200300000100000000100200000100200000000100000100000100200300400500000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 164, 165, 167, 171, 172, 174, 177, 181, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=190) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 164, 165, 167, 171, 172, 174, 177, 181, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 3812 (start 12) gridRef14x007 := runRef14x007

theorem grid : Lift.gate 191 14 12 frame split 30757
    (Carrier.stop 191 schedule gridRef14x007) = true := by decide +kernel

theorem entered : Lift.Entry rule 30757 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,28,29⟩ 190 12 30757
    (Carrier.stop 191 schedule gridRef14x007) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30757 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30757 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 164, 165, 167, 171, 172, 174, 177, 181, 186]

theorem transferred : RawEntry witness split 30757 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30757 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30757 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30757) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30757+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30757) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30757 frame ∧
      Highway (fun i => orbit v (30757+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x007
