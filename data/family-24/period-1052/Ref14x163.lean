import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x163 233 0xd00e00000100200300400500600700800900a00b00c00d00e00f00000000000100200300400500600000000000000100200300000000000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 13117
#last_grid gridRef14x163 runRef14x163

namespace Ref14x163
def rule := Lift.literal 232 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 197, 198, 202, 203, 204, 205, 212, 213, 214, 230]
def split : Second.Split 12 := ⟨8,9,5,1,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00000100200300400500600700800900a00b00c00d00e00f00000000000100200300400500600000000000000100200300000000000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 197, 198, 202, 203, 204, 205, 212, 213, 214, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 197, 198, 202, 203, 204, 205, 212, 213, 214, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 13117 (start 22) gridRef14x163 := runRef14x163

theorem grid : Lift.gate 233 13 22 frame split 87803
    (Carrier.stop 233 schedule gridRef14x163) = true := by decide +kernel

theorem entered : Lift.Entry rule 87803 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,44,43⟩ 232 22 87803
    (Carrier.stop 233 schedule gridRef14x163) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87803 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87803 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 197, 198, 202, 203, 204, 205, 212, 213, 214]

theorem transferred : RawEntry witness split 87803 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87803 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87803 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87803) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87803+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87803) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87803 frame ∧
      Highway (fun i => orbit v (87803+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x163
