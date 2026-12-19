import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x431 225 0x1001101200000000100000000000000100200000100200300000100200300000000000100000000100200000000100200000000000000100200000000000000000000000000100200000000100000100000100200000100000000000000000000100000000100000100200000100000100200000000000000000000100000000100200300000100200000100000000000000000000000100200000000100200300000000100200300400500000100000000100200300400500600700000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 8928
#last_grid gridRef17x431 runRef17x431

namespace Ref17x431
def rule := Lift.literal 224 [15, 32, 49, 66, 83, 99, 107, 108, 110, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 136, 140, 141, 143, 144, 145, 146, 147, 148, 151, 153, 156, 158, 159, 161, 162, 163, 164, 165, 166, 168, 171, 173, 175, 176, 179, 180, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 195, 196, 199, 200, 202, 203, 204, 208, 212, 215, 216, 217, 218, 220, 221]
def split : Second.Split 15 := ⟨11,1,0,1,12,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0x1001101200000000100000000000000100200000100200300000100200300000000000100000000100200000000100200000000000000100200000000000000000000000000100200000000100000100000100200000100000000000000000000100000000100000100200000100000100200000000000000000000100000000100200300000100200000100000000000000000000000100200000000100200300000000100200300400500000100000000100200300400500600700000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[15, 32, 49, 66, 83, 99, 107, 108, 110, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 136, 140, 141, 143, 144, 145, 146, 147, 148, 151, 153, 156, 158, 159, 161, 162, 163, 164, 165, 166, 168, 171, 173, 175, 176, 179, 180, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 195, 196, 199, 200, 202, 203, 204, 208, 212, 215, 216, 217, 218, 220, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=224) (rs:=[15, 32, 49, 66, 83, 99, 107, 108, 110, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 136, 140, 141, 143, 144, 145, 146, 147, 148, 151, 153, 156, 158, 159, 161, 162, 163, 164, 165, 166, 168, 171, 173, 175, 176, 179, 180, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 195, 196, 199, 200, 202, 203, 204, 208, 212, 215, 216, 217, 218, 220, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 8928 (start 24) gridRef17x431 := runRef17x431

theorem grid : Lift.gate 225 13 24 frame split 79961
    (Carrier.stop 225 schedule gridRef17x431) = true := by decide +kernel

theorem entered : Lift.Entry rule 79961 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,39,44⟩ 224 24 79961
    (Carrier.stop 225 schedule gridRef17x431) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79961 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79961 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [15, 32, 49, 66, 83, 99, 107, 108, 110, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 136, 140, 141, 143, 144, 145, 146, 147, 148, 151, 153, 156, 158, 159, 161, 162, 163, 164, 165, 166, 168, 171, 173, 175, 176, 179, 180, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 195, 196, 199, 200, 202, 203, 204, 208, 212, 215, 216, 217, 218, 220, 221]

theorem transferred : RawEntry witness split 79961 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79961 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79961 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=79961) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79961+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=79961) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79961 frame ∧
      Highway (fun i => orbit v (79961+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x431
