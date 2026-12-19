import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1090 238 0x1001101200000100000100000000000100000000100000100000000100200000100200000100200000100000000000000100200000000100000000000100000000100200300400000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 50 "" 16384 16759
#last_grid gridRef17x1090 runRef17x1090

namespace Ref17x1090
def rule := Lift.literal 237 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 214, 217, 220, 221, 223, 225, 226, 228, 229, 230, 232, 234]
def split : Second.Split 15 := ⟨4,12,2,8,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-45,31),.west⟩
def schedule := 0x1001101200000100000100000000000100000000100000100000000100200000100200000100200000100000000000000100200000000100000000000100000000100200300400000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 214, 217, 220, 221, 223, 225, 226, 228, 229, 230, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=237) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 214, 217, 220, 221, 223, 225, 226, 228, 229, 230, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 16759 (start 50) gridRef17x1090 := runRef17x1090

theorem grid : Lift.gate 238 18 50 frame split 134282
    (Carrier.stop 238 schedule gridRef17x1090) = true := by decide +kernel

theorem entered : Lift.Entry rule 134282 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-46,-16,56,54⟩ 237 50 134282
    (Carrier.stop 238 schedule gridRef17x1090) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 134282 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 134282 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 214, 217, 220, 221, 223, 225, 226, 228, 229, 230, 232, 234]

theorem transferred : RawEntry witness split 134282 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 134282 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 134282 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=134282) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (134282+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=134282) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 134282 frame ∧
      Highway (fun i => orbit v (134282+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1090
