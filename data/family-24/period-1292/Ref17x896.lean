import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x896 225 0x1000000100200000000100200000100000100200000100200300000100000100000100200300400000100000100200000100200300000000000100000000100200000000100200000100000100200300000100000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 8235
#last_grid gridRef17x896 runRef17x896

namespace Ref17x896
def rule := Lift.literal 224 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 175, 177, 180, 181, 184, 185, 187, 188, 189, 193, 196, 198, 203, 205, 207, 211, 214, 216, 219, 220, 223]
def split : Second.Split 15 := ⟨4,0,0,8,13,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0x1000000100200000000100200000100000100200000100200300000100000100000100200300400000100000100200000100200300000000000100000000100200000000100200000100000100200300000100000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 175, 177, 180, 181, 184, 185, 187, 188, 189, 193, 196, 198, 203, 205, 207, 211, 214, 216, 219, 220, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=224) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 175, 177, 180, 181, 184, 185, 187, 188, 189, 193, 196, 198, 203, 205, 207, 211, 214, 216, 219, 220, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 8235 (start 23) gridRef17x896 := runRef17x896

theorem grid : Lift.gate 225 23 23 frame split 60251
    (Carrier.stop 225 schedule gridRef17x896) = true := by decide +kernel

theorem entered : Lift.Entry rule 60251 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,36,35⟩ 224 23 60251
    (Carrier.stop 225 schedule gridRef17x896) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60251 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60251 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 171, 175, 177, 180, 181, 184, 185, 187, 188, 189, 193, 196, 198, 203, 205, 207, 211, 214, 216, 219, 220, 223]

theorem transferred : RawEntry witness split 60251 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60251 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60251 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60251) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60251+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60251) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60251 frame ∧
      Highway (fun i => orbit v (60251+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x896
