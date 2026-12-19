import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x616 246 0xf01001100000000000100000000100200300400500000100200000100200000100200000000100200000000100000000000000000000100000000000000000000100000000000100000000000000100200300000000000000100200300000100000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 21118
#last_grid gridRef16x616 runRef16x616

namespace Ref16x616
def rule := Lift.literal 245 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 187, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 231, 237, 238, 240, 241, 242]
def split : Second.Split 14 := ⟨8,10,13,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,31),.north⟩
def schedule := 0xf01001100000000000100000000100200300400500000100200000100200000100200000000100200000000100000000000000000000100000000000000000000100000000000100000000000000100200300000000000000100200300000100000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 187, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 231, 237, 238, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=245) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 187, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 231, 237, 238, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 21118 (start 26) gridRef16x616 := runRef16x616

theorem grid : Lift.gate 246 13 26 frame split 148563
    (Carrier.stop 246 schedule gridRef16x616) = true := by decide +kernel

theorem entered : Lift.Entry rule 148563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-16,54,49⟩ 245 26 148563
    (Carrier.stop 246 schedule gridRef16x616) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 148563 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 148563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 187, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 231, 237, 238, 240, 241, 242]

theorem transferred : RawEntry witness split 148563 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 148563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 148563 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=148563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (148563+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=148563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 148563 frame ∧
      Highway (fun i => orbit v (148563+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x616
