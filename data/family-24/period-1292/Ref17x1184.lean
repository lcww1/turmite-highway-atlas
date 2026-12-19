import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1184 206 0x1001101200000000000100000000100000000000100200000000000100200000000000100200000000100200300000100200000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 4665
#last_grid gridRef17x1184 runRef17x1184

namespace Ref17x1184
def rule := Lift.literal 205 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 175, 179, 180, 183, 184, 185, 188, 189, 190, 193, 194, 195, 197, 198, 200, 201, 202]
def split : Second.Split 15 := ⟨5,4,0,7,9,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1001101200000000000100000000100000000000100200000000000100200000000000100200000000100200300000100200000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 175, 179, 180, 183, 184, 185, 188, 189, 190, 193, 194, 195, 197, 198, 200, 201, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=205) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 175, 179, 180, 183, 184, 185, 188, 189, 190, 193, 194, 195, 197, 198, 200, 201, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 4665 (start 21) gridRef17x1184 := runRef17x1184

theorem grid : Lift.gate 206 20 21 frame split 34707
    (Carrier.stop 206 schedule gridRef17x1184) = true := by decide +kernel

theorem entered : Lift.Entry rule 34707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,29,26⟩ 205 21 34707
    (Carrier.stop 206 schedule gridRef17x1184) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34707 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 175, 179, 180, 183, 184, 185, 188, 189, 190, 193, 194, 195, 197, 198, 200, 201, 202]

theorem transferred : RawEntry witness split 34707 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34707 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=34707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34707+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=34707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34707 frame ∧
      Highway (fun i => orbit v (34707+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1184
