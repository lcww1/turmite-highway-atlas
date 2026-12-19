import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x660 252 0x1000000000100000000100000100000100200000000100200300000100200300400000100200000100200300400000000100200300400000100200000100000100000000100200300000100000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 6910
#last_grid gridRef17x660 runRef17x660

namespace Ref17x660
def rule := Lift.literal 251 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 208, 210, 212, 215, 220, 221, 226, 229, 234, 238, 239, 242, 244, 246, 247, 249, 250]
def split : Second.Split 15 := ⟨10,0,11,2,13,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000000100000000100000100000100200000000100200300000100200300400000100200000100200300400000000100200300400000100200000100000100000000100200300000100000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 208, 210, 212, 215, 220, 221, 226, 229, 234, 238, 239, 242, 244, 246, 247, 249, 250]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=251) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 208, 210, 212, 215, 220, 221, 226, 229, 234, 238, 239, 242, 244, 246, 247, 249, 250]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 6910 (start 23) gridRef17x660 := runRef17x660

theorem grid : Lift.gate 252 15 23 frame split 72582
    (Carrier.stop 252 schedule gridRef17x660) = true := by decide +kernel

theorem entered : Lift.Entry rule 72582 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,34,43⟩ 251 23 72582
    (Carrier.stop 252 schedule gridRef17x660) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72582 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72582 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 250 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 208, 210, 212, 215, 220, 221, 226, 229, 234, 238, 239, 242, 244, 246, 247, 249, 250]

theorem transferred : RawEntry witness split 72582 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72582 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72582 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=72582) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72582+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=72582) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72582 frame ∧
      Highway (fun i => orbit v (72582+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x660
