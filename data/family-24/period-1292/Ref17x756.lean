import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x756 234 0x1001100000000000100200300400000100000100000000000000100200300000100000100200300400500600000100000100000000000000000100200000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 6343
#last_grid gridRef17x756 runRef17x756

namespace Ref17x756
def rule := Lift.literal 233 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 211, 213, 217, 218, 219, 220, 222, 224, 229, 230, 231]
def split : Second.Split 15 := ⟨3,5,4,9,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001100000000000100200300400000100000100000000000000100200300000100000100200300400500600000100000100000000000000000100200000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 211, 213, 217, 218, 219, 220, 222, 224, 229, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=233) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 211, 213, 217, 218, 219, 220, 222, 224, 229, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 6343 (start 23) gridRef17x756 := runRef17x756

theorem grid : Lift.gate 234 15 23 frame split 71584
    (Carrier.stop 234 schedule gridRef17x756) = true := by decide +kernel

theorem entered : Lift.Entry rule 71584 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,34,46⟩ 233 23 71584
    (Carrier.stop 234 schedule gridRef17x756) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71584 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71584 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 211, 213, 217, 218, 219, 220, 222, 224, 229, 230, 231]

theorem transferred : RawEntry witness split 71584 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71584 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71584 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=71584) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71584+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=71584) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71584 frame ∧
      Highway (fun i => orbit v (71584+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x756
