import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1323 240 0x1001100000000000100000000000000100000000100000100000100200300400000000000000000000100200300400000000000000000100000100200000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 6429
#last_grid gridRef17x1323 runRef17x1323

namespace Ref17x1323
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 218, 223, 225, 227, 228, 230, 231, 232, 233, 235, 236, 237]
def split : Second.Split 15 := ⟨7,1,4,5,12,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001100000000000100000000000000100000000100000100000100200300400000000000000000000100200300400000000000000000100000100200000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 218, 223, 225, 227, 228, 230, 231, 232, 233, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 218, 223, 225, 227, 228, 230, 231, 232, 233, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 6429 (start 23) gridRef17x1323 := runRef17x1323

theorem grid : Lift.gate 240 15 23 frame split 70820
    (Carrier.stop 240 schedule gridRef17x1323) = true := by decide +kernel

theorem entered : Lift.Entry rule 70820 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,30,47⟩ 239 23 70820
    (Carrier.stop 240 schedule gridRef17x1323) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70820 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70820 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 218, 223, 225, 227, 228, 230, 231, 232, 233, 235, 236, 237]

theorem transferred : RawEntry witness split 70820 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70820 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70820 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=70820) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70820+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=70820) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70820 frame ∧
      Highway (fun i => orbit v (70820+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1323
