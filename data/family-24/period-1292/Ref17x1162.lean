import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1162 227 0x1001100000100000000000100200300400000100200000100200300000000100000000000100200300000000100000100200000000000000100200300400500000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 10353
#last_grid gridRef17x1162 runRef17x1162

namespace Ref17x1162
def rule := Lift.literal 226 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 190, 191, 192, 193, 196, 198, 199, 203, 204, 205, 207, 208, 212, 215, 220, 221, 222, 224]
def split : Second.Split 15 := ⟨5,2,10,7,11,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1001100000100000000000100200300400000100200000100200300000000100000000000100200300000000100000100200000000000000100200300400500000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 190, 191, 192, 193, 196, 198, 199, 203, 204, 205, 207, 208, 212, 215, 220, 221, 222, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=226) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 190, 191, 192, 193, 196, 198, 199, 203, 204, 205, 207, 208, 212, 215, 220, 221, 222, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 10353 (start 19) gridRef17x1162 := runRef17x1162

theorem grid : Lift.gate 227 13 19 frame split 86967
    (Carrier.stop 227 schedule gridRef17x1162) = true := by decide +kernel

theorem entered : Lift.Entry rule 86967 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,39,45⟩ 226 19 86967
    (Carrier.stop 227 schedule gridRef17x1162) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86967 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86967 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 190, 191, 192, 193, 196, 198, 199, 203, 204, 205, 207, 208, 212, 215, 220, 221, 222, 224]

theorem transferred : RawEntry witness split 86967 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86967 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86967 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=86967) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86967+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=86967) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86967 frame ∧
      Highway (fun i => orbit v (86967+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1162
