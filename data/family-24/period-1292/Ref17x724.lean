import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x724 261 0x1001101201300000000000100000100200000100200300400500000100000100200300400500000000100000000000000100000100200300400500600700000100000000000000000100200300400500600000100200300400500000000100200300400500000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 7945
#last_grid gridRef17x724 runRef17x724

namespace Ref17x724
def rule := Lift.literal 260 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 199, 200, 206, 213, 214, 215, 216, 217, 219, 227, 229, 230, 231, 232, 234, 235, 241, 243, 249, 252, 254, 255, 256]
def split : Second.Split 15 := ⟨3,3,4,9,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001101201300000000000100000100200000100200300400500000100000100200300400500000000100000000000000100000100200300400500600700000100000000000000000100200300400500600000100200300400500000000100200300400500000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 261 schedule :=
  Lift.checked (k:=260) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 199, 200, 206, 213, 214, 215, 216, 217, 219, 227, 229, 230, 231, 232, 234, 235, 241, 243, 249, 252, 254, 255, 256]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=260) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 199, 200, 206, 213, 214, 215, 216, 217, 219, 227, 229, 230, 231, 232, 234, 235, 241, 243, 249, 252, 254, 255, 256]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 261 schedule 7945 (start 25) gridRef17x724 := runRef17x724

theorem grid : Lift.gate 261 18 25 frame split 80548
    (Carrier.stop 261 schedule gridRef17x724) = true := by decide +kernel

theorem entered : Lift.Entry rule 80548 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-26,32,45⟩ 260 25 80548
    (Carrier.stop 261 schedule gridRef17x724) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80548 ≤ 260 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80548 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 256 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 199, 200, 206, 213, 214, 215, 216, 217, 219, 227, 229, 230, 231, 232, 234, 235, 241, 243, 249, 252, 254, 255, 256]

theorem transferred : RawEntry witness split 80548 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80548 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80548 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=80548) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80548+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=80548) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 260 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80548 frame ∧
      Highway (fun i => orbit v (80548+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=260) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x724
