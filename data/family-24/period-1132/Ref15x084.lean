import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x084 217 0xe00f00000000100200000000000100000000100000000100000000100000000000100200300000000100000000100000000100000100200300000000100200300400500000100200000100000100200000100200300400500600000000000100000000100000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 5121
#last_grid gridRef15x084 runRef15x084

namespace Ref15x084
def rule := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 155, 156, 163, 166, 168, 171, 177, 178, 182, 184, 185, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202, 203, 205, 206, 208, 209, 210, 213, 214]
def split : Second.Split 13 := ⟨10,5,13,0,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000100200000000000100000000100000000100000000100000000000100200300000000100000000100000000100000100200300000000100200300400500000100200000100000100200000100200300400500600000000000100000000100000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 155, 156, 163, 166, 168, 171, 177, 178, 182, 184, 185, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202, 203, 205, 206, 208, 209, 210, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=216) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 155, 156, 163, 166, 168, 171, 177, 178, 182, 184, 185, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202, 203, 205, 206, 208, 209, 210, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 5121 (start 17) gridRef15x084 := runRef15x084

theorem grid : Lift.gate 217 18 17 frame split 46511
    (Carrier.stop 217 schedule gridRef15x084) = true := by decide +kernel

theorem entered : Lift.Entry rule 46511 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-23,34,40⟩ 216 17 46511
    (Carrier.stop 217 schedule gridRef15x084) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46511 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46511 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 155, 156, 163, 166, 168, 171, 177, 178, 182, 184, 185, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202, 203, 205, 206, 208, 209, 210, 213, 214]

theorem transferred : RawEntry witness split 46511 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46511 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46511 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46511) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46511+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46511) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46511 frame ∧
      Highway (fun i => orbit v (46511+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x084
