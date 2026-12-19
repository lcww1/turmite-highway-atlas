import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x332 204 0xd00e00f01001101201301401500000000100000000000100200000000100200000100200000100000000100000000100000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4538
#last_grid gridRef14x332 runRef14x332

namespace Ref14x332
def rule := Lift.literal 203 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 176, 177, 179, 182, 185, 186, 189, 190, 191, 193, 194]
def split : Second.Split 12 := ⟨7,7,5,2,3,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01001101201301401500000000100000000000100200000000100200000100200000100000000100000000100000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 176, 177, 179, 182, 185, 186, 189, 190, 191, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=203) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 176, 177, 179, 182, 185, 186, 189, 190, 191, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 4538 (start 15) gridRef14x332 := runRef14x332

theorem grid : Lift.gate 204 13 15 frame split 34705
    (Carrier.stop 204 schedule gridRef14x332) = true := by decide +kernel

theorem entered : Lift.Entry rule 34705 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-21,32,31⟩ 203 15 34705
    (Carrier.stop 204 schedule gridRef14x332) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34705 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34705 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 176, 177, 179, 182, 185, 186, 189, 190, 191, 193, 194]

theorem transferred : RawEntry witness split 34705 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34705 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34705 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34705) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34705+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34705) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34705 frame ∧
      Highway (fun i => orbit v (34705+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x332
