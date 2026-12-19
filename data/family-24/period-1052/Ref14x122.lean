import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x122 209 0xd00e00f01001101200000000100000000000100000100000100000100000000000000100200300400500600700800000000000100200000000100200000000000000100200000100200300000000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5262
#last_grid gridRef14x122 runRef14x122

namespace Ref14x122
def rule := Lift.literal 208 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 158, 162, 165, 166, 167, 168, 171, 172, 175, 176, 177, 186, 187, 188, 189, 191, 193, 195, 197, 198, 199, 201, 202]
def split : Second.Split 12 := ⟨0,9,5,9,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f01001101200000000100000000000100000100000100000100000000000000100200300400500600700800000000000100200000000100200000000000000100200000100200300000000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 158, 162, 165, 166, 167, 168, 171, 172, 175, 176, 177, 186, 187, 188, 189, 191, 193, 195, 197, 198, 199, 201, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=208) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 158, 162, 165, 166, 167, 168, 171, 172, 175, 176, 177, 186, 187, 188, 189, 191, 193, 195, 197, 198, 199, 201, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 5262 (start 16) gridRef14x122 := runRef14x122

theorem grid : Lift.gate 209 14 16 frame split 38541
    (Carrier.stop 209 schedule gridRef14x122) = true := by decide +kernel

theorem entered : Lift.Entry rule 38541 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,33,31⟩ 208 16 38541
    (Carrier.stop 209 schedule gridRef14x122) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38541 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38541 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 158, 162, 165, 166, 167, 168, 171, 172, 175, 176, 177, 186, 187, 188, 189, 191, 193, 195, 197, 198, 199, 201, 202]

theorem transferred : RawEntry witness split 38541 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38541 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38541 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38541) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38541+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38541) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38541 frame ∧
      Highway (fun i => orbit v (38541+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x122
