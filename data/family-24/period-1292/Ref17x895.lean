import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x895 218 0x1001101201300000100000000100000100200300400000100200000100000100000100000000000000000000100000000000000000100000100200300400500000000000100200300400500600700800900a00000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 6004
#last_grid gridRef17x895 runRef17x895

namespace Ref17x895
def rule := Lift.literal 217 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 196, 198, 200, 203, 208, 210, 211, 213]
def split : Second.Split 15 := ⟨3,13,15,9,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001101201300000100000000100000100200300400000100200000100000100000100000000000000000000100000000000000000100000100200300400500000000000100200300400500600700800900a00000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 196, 198, 200, 203, 208, 210, 211, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=217) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 196, 198, 200, 203, 208, 210, 211, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 6004 (start 25) gridRef17x895 := runRef17x895

theorem grid : Lift.gate 218 24 25 frame split 50477
    (Carrier.stop 218 schedule gridRef17x895) = true := by decide +kernel

theorem entered : Lift.Entry rule 50477 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-18,39,35⟩ 217 25 50477
    (Carrier.stop 218 schedule gridRef17x895) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50477 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50477 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 181, 183, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 196, 198, 200, 203, 208, 210, 211, 213]

theorem transferred : RawEntry witness split 50477 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50477 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50477 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=50477) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50477+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=50477) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50477 frame ∧
      Highway (fun i => orbit v (50477+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x895
