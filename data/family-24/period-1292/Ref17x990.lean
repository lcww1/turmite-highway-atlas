import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x990 227 0x1001100000100000100200300000000100200000000100200300400000100200000000000100000100200300400000000100200300400000000100000100200300400500000000100000000100200000100000000100000000000100200000000100200300400500000000100000000100200300000000100000000000100200300000100000100200300400000100000100200300000000000100200000000100200000100200300400000100000100200000000100000100200300400500600700800900a00b00c00d00e00f01001101201301401500000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 6552
#last_grid gridRef17x990 runRef17x990

namespace Ref17x990
def rule := Lift.literal 226 [15, 32, 49, 66, 83, 105, 107, 108, 111, 113, 118, 121, 122, 125, 126, 127, 131, 133, 138, 140, 144, 145, 146, 148, 149, 153, 154, 156, 157, 163, 164, 167, 168, 169, 171, 172, 174, 177, 178, 180, 181, 187, 189, 190, 195, 196, 201, 203, 204, 205, 208, 213, 214, 217, 218, 222, 224]
def split : Second.Split 15 := ⟨8,8,1,4,5,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,17),.north⟩
def schedule := 0x1001100000100000100200300000000100200000000100200300400000100200000000000100000100200300400000000100200300400000000100000100200300400500000000100000000100200000100000000100000000000100200000000100200300400500000000100000000100200300000000100000000000100200300000100000100200300400000100000100200300000000000100200000000100200000100200300400000100000100200000000100000100200300400500600700800900a00b00c00d00e00f01001101201301401500000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[15, 32, 49, 66, 83, 105, 107, 108, 111, 113, 118, 121, 122, 125, 126, 127, 131, 133, 138, 140, 144, 145, 146, 148, 149, 153, 154, 156, 157, 163, 164, 167, 168, 169, 171, 172, 174, 177, 178, 180, 181, 187, 189, 190, 195, 196, 201, 203, 204, 205, 208, 213, 214, 217, 218, 222, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=226) (rs:=[15, 32, 49, 66, 83, 105, 107, 108, 111, 113, 118, 121, 122, 125, 126, 127, 131, 133, 138, 140, 144, 145, 146, 148, 149, 153, 154, 156, 157, 163, 164, 167, 168, 169, 171, 172, 174, 177, 178, 180, 181, 187, 189, 190, 195, 196, 201, 203, 204, 205, 208, 213, 214, 217, 218, 222, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 6552 (start 17) gridRef17x990 := runRef17x990

theorem grid : Lift.gate 227 13 17 frame split 65587
    (Carrier.stop 227 schedule gridRef17x990) = true := by decide +kernel

theorem entered : Lift.Entry rule 65587 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,39,34⟩ 226 17 65587
    (Carrier.stop 227 schedule gridRef17x990) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65587 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65587 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 105, 107, 108, 111, 113, 118, 121, 122, 125, 126, 127, 131, 133, 138, 140, 144, 145, 146, 148, 149, 153, 154, 156, 157, 163, 164, 167, 168, 169, 171, 172, 174, 177, 178, 180, 181, 187, 189, 190, 195, 196, 201, 203, 204, 205, 208, 213, 214, 217, 218, 222, 224]

theorem transferred : RawEntry witness split 65587 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65587 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65587 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=65587) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65587+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=65587) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65587 frame ∧
      Highway (fun i => orbit v (65587+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x990
