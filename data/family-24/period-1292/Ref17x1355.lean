import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1355 254 0x1001101200000100000000100200000000100200000100200300400000000100200300000000000100200300000000000100200000100000100200300400000100200000000000100200000000100000100000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 8588
#last_grid gridRef17x1355 runRef17x1355

namespace Ref17x1355
def rule := Lift.literal 253 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 201, 203, 204, 207, 208, 209, 212, 217, 219, 222, 223, 224, 228, 229, 230, 234, 235, 240, 243, 244, 247, 248, 250]
def split : Second.Split 15 := ⟨6,0,11,6,13,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1001101200000100000000100200000000100200000100200300400000000100200300000000000100200300000000000100200000100000100200300400000100200000000000100200000000100000100000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 254 schedule :=
  Lift.checked (k:=253) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 201, 203, 204, 207, 208, 209, 212, 217, 219, 222, 223, 224, 228, 229, 230, 234, 235, 240, 243, 244, 247, 248, 250]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=253) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 201, 203, 204, 207, 208, 209, 212, 217, 219, 222, 223, 224, 228, 229, 230, 234, 235, 240, 243, 244, 247, 248, 250]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 254 schedule 8588 (start 24) gridRef17x1355 := runRef17x1355

theorem grid : Lift.gate 254 20 24 frame split 85178
    (Carrier.stop 254 schedule gridRef17x1355) = true := by decide +kernel

theorem entered : Lift.Entry rule 85178 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-27,32,49⟩ 253 24 85178
    (Carrier.stop 254 schedule gridRef17x1355) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85178 ≤ 253 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85178 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 250 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 201, 203, 204, 207, 208, 209, 212, 217, 219, 222, 223, 224, 228, 229, 230, 234, 235, 240, 243, 244, 247, 248, 250]

theorem transferred : RawEntry witness split 85178 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85178 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85178 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=85178) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85178+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=85178) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 253 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85178 frame ∧
      Highway (fun i => orbit v (85178+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=253) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1355
