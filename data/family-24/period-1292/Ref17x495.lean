import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x495 187 0x1000000100200000000000100200300400500600700000100000000100200000100000100200300000000100000000100000000000000000100200300000000000100000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 3889
#last_grid gridRef17x495 runRef17x495

namespace Ref17x495
def rule := Lift.literal 186 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 144, 145, 146, 150, 151, 152, 153, 154, 156, 157, 159, 160, 164, 166, 169, 170, 172, 180, 181, 182, 185]
def split : Second.Split 15 := ⟨2,2,15,10,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000100200000000000100200300400500600700000100000000100200000100000100200300000000100000000100000000000000000100200300000000000100000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 144, 145, 146, 150, 151, 152, 153, 154, 156, 157, 159, 160, 164, 166, 169, 170, 172, 180, 181, 182, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=186) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 144, 145, 146, 150, 151, 152, 153, 154, 156, 157, 159, 160, 164, 166, 169, 170, 172, 180, 181, 182, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3889 (start 22) gridRef17x495 := runRef17x495

theorem grid : Lift.gate 187 13 22 frame split 53143
    (Carrier.stop 187 schedule gridRef17x495) = true := by decide +kernel

theorem entered : Lift.Entry rule 53143 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-18,46,31⟩ 186 22 53143
    (Carrier.stop 187 schedule gridRef17x495) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53143 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53143 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 144, 145, 146, 150, 151, 152, 153, 154, 156, 157, 159, 160, 164, 166, 169, 170, 172, 180, 181, 182, 185]

theorem transferred : RawEntry witness split 53143 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53143 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53143 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=53143) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53143+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=53143) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53143 frame ∧
      Highway (fun i => orbit v (53143+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x495
