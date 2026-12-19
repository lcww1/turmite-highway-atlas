import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x112 203 0x1001100000100200300400500000000100200300400000000000000000000100000100200300400500000000000100200300400500600700800900a00000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 4559
#last_grid gridRef17x112 runRef17x112

namespace Ref17x112
def rule := Lift.literal 202 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 188, 193, 194, 200]
def split : Second.Split 15 := ⟨0,7,0,12,6,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0x1001100000100200300400500000000100200300400000000000000000000100000100200300400500000000000100200300400500600700800900a00000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 188, 193, 194, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=202) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 188, 193, 194, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 4559 (start 23) gridRef17x112 := runRef17x112

theorem grid : Lift.gate 203 21 23 frame split 44303
    (Carrier.stop 203 schedule gridRef17x112) = true := by decide +kernel

theorem entered : Lift.Entry rule 44303 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,39,33⟩ 202 23 44303
    (Carrier.stop 203 schedule gridRef17x112) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44303 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44303 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 188, 193, 194, 200]

theorem transferred : RawEntry witness split 44303 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44303 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44303 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=44303) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44303+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=44303) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44303 frame ∧
      Highway (fun i => orbit v (44303+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x112
