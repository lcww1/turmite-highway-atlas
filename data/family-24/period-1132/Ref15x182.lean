import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x182 240 0xe00f00000100200300400500600700000000000100200300000000100000100000100200000000100000000100000100200000000000000100200000000100000000000000000100200300400500000000000100000000000000000100200300000000100200000100000000100200300000000100200300400500000000000000100200000000000000000000100200300000100200300000000100200300000100200000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 28 "" 16384 32524
#last_grid gridRef15x182 runRef15x182

namespace Ref15x182
def rule := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 185, 186, 187, 193, 194, 195, 196, 197, 199, 200, 203, 204, 205, 206, 209, 211, 212, 214, 215, 218, 220, 222, 223, 227, 228, 229, 237]
def split : Second.Split 13 := ⟨9,10,13,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-11),.east⟩
def schedule := 0xe00f00000100200300400500600700000000000100200300000000100000100000100200000000100000000100000100200000000000000100200000000100000000000000000100200300400500000000000100000000000000000100200300000000100200000100000000100200300000000100200300400500000000000000100200000000000000000000100200300000100200300000000100200300000100200000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 185, 186, 187, 193, 194, 195, 196, 197, 199, 200, 203, 204, 205, 206, 209, 211, 212, 214, 215, 218, 220, 222, 223, 227, 228, 229, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 185, 186, 187, 193, 194, 195, 196, 197, 199, 200, 203, 204, 205, 206, 209, 211, 212, 214, 215, 218, 220, 222, 223, 227, 228, 229, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 32524 (start 28) gridRef15x182 := runRef15x182

theorem grid : Lift.gate 240 27 28 frame split 183930
    (Carrier.stop 240 schedule gridRef15x182) = true := by decide +kernel

theorem entered : Lift.Entry rule 183930 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-26,57,67⟩ 239 28 183930
    (Carrier.stop 240 schedule gridRef15x182) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 183930 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 183930 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 185, 186, 187, 193, 194, 195, 196, 197, 199, 200, 203, 204, 205, 206, 209, 211, 212, 214, 215, 218, 220, 222, 223, 227, 228, 229, 237]

theorem transferred : RawEntry witness split 183930 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 183930 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 183930 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=183930) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (183930+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=183930) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 183930 frame ∧
      Highway (fun i => orbit v (183930+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x182
