import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x194 204 0x1001100000100000100000100000000000000000000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 49 "" 16384 8726
#last_grid gridRef17x194 runRef17x194

namespace Ref17x194
def rule := Lift.literal 203 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 194, 195, 197, 199, 201]
def split : Second.Split 15 := ⟨12,1,13,0,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-44,30),.west⟩
def schedule := 0x1001100000100000100000100000000000000000000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 194, 195, 197, 199, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=203) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 194, 195, 197, 199, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 8726 (start 49) gridRef17x194 := runRef17x194

theorem grid : Lift.gate 204 16 49 frame split 94192
    (Carrier.stop 204 schedule gridRef17x194) = true := by decide +kernel

theorem entered : Lift.Entry rule 94192 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-45,-11,55,46⟩ 203 49 94192
    (Carrier.stop 204 schedule gridRef17x194) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94192 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94192 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 194, 195, 197, 199, 201]

theorem transferred : RawEntry witness split 94192 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94192 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94192 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=94192) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94192+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=94192) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94192 frame ∧
      Highway (fun i => orbit v (94192+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x194
