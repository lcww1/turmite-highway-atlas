import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x224 231 0xe00f01000000000000000100000100000100000100000100000000000100000100000000100000000100000000100000000000000000100200300000000100200000000000100000000100000100200300400500600700000000100000100200300400500000100000000100200300000100200300000000000000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 7543
#last_grid gridRef15x224 runRef15x224

namespace Ref15x224
def rule := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 214, 216, 218, 220, 222, 224, 225, 226, 227]
def split : Second.Split 13 := ⟨9,7,13,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01000000000000000100000100000100000100000100000000000100000100000000100000000100000000100000000000000000100200300000000100200000000000100000000100000100200300400500600700000000100000100200300400500000100000000100200300000100200300000000000000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 214, 216, 218, 220, 222, 224, 225, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 214, 216, 218, 220, 222, 224, 225, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 7543 (start 15) gridRef15x224 := runRef15x224

theorem grid : Lift.gate 231 13 15 frame split 58563
    (Carrier.stop 231 schedule gridRef15x224) = true := by decide +kernel

theorem entered : Lift.Entry rule 58563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,40,36⟩ 230 15 58563
    (Carrier.stop 231 schedule gridRef15x224) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58563 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 214, 216, 218, 220, 222, 224, 225, 226, 227]

theorem transferred : RawEntry witness split 58563 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58563 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58563+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58563 frame ∧
      Highway (fun i => orbit v (58563+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x224
