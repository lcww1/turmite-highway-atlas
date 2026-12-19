import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x728 225 0xe00f01000000100200300400000000100200000100000100200000000000000000000000100200300000000000100200300000000100200000000000100000000100000100200300400500600700000000100000100200300400500000100000000100200300000100200300000000000000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 5283
#last_grid gridRef15x728 runRef15x728

namespace Ref15x728
def rule := Lift.literal 224 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 204, 205, 206, 207, 210, 212, 215, 216, 221]
def split : Second.Split 13 := ⟨6,7,13,4,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01000000100200300400000000100200000100000100200000000000000000000000100200300000000000100200300000000100200000000000100000000100000100200300400500600700000000100000100200300400500000100000000100200300000100200300000000000000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 204, 205, 206, 207, 210, 212, 215, 216, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 204, 205, 206, 207, 210, 212, 215, 216, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 5283 (start 13) gridRef15x728 := runRef15x728

theorem grid : Lift.gate 225 13 13 frame split 46855
    (Carrier.stop 225 schedule gridRef15x728) = true := by decide +kernel

theorem entered : Lift.Entry rule 46855 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,34,30⟩ 224 13 46855
    (Carrier.stop 225 schedule gridRef15x728) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46855 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46855 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 204, 205, 206, 207, 210, 212, 215, 216, 221]

theorem transferred : RawEntry witness split 46855 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46855 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46855 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46855) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46855+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46855) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46855 frame ∧
      Highway (fun i => orbit v (46855+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x728
