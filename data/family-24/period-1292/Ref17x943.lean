import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x943 224 0x1001101201300000100200000000000100200000100200000100000100000000100000100000000000100000000100200300400500000100200300000000000100200300400500000000100200000000100000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 7411
#last_grid gridRef17x943 runRef17x943

namespace Ref17x943
def rule := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 172, 175, 176, 182, 183, 184, 188, 194, 195, 197, 198, 199, 201, 203, 204, 206, 208, 211, 214, 215, 216, 219]
def split : Second.Split 15 := ⟨8,11,0,4,2,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0x1001101201300000100200000000000100200000100200000100000100000000100000100000000000100000000100200300400500000100200300000000000100200300400500000000100200000000100000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 172, 175, 176, 182, 183, 184, 188, 194, 195, 197, 198, 199, 201, 203, 204, 206, 208, 211, 214, 215, 216, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 172, 175, 176, 182, 183, 184, 188, 194, 195, 197, 198, 199, 201, 203, 204, 206, 208, 211, 214, 215, 216, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 7411 (start 26) gridRef17x943 := runRef17x943

theorem grid : Lift.gate 224 20 26 frame split 55703
    (Carrier.stop 224 schedule gridRef17x943) = true := by decide +kernel

theorem entered : Lift.Entry rule 55703 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,37,37⟩ 223 26 55703
    (Carrier.stop 224 schedule gridRef17x943) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55703 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55703 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 172, 175, 176, 182, 183, 184, 188, 194, 195, 197, 198, 199, 201, 203, 204, 206, 208, 211, 214, 215, 216, 219]

theorem transferred : RawEntry witness split 55703 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55703 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55703 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55703) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55703+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55703) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55703 frame ∧
      Highway (fun i => orbit v (55703+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x943
