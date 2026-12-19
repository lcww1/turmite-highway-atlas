import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x659 239 0x1001101201300000100200300000100000100000000000000000100000000000000100000100000100200300400000000000100200300400500000100000000000100000000100000100000100000100000100000000000100200000000000100000000000100200300000100200300000100000000100200300400500600700000100200000000000100000100000100000000000000000100000000100000100000000000000000100000000000000100200000000100200300400500000000000100000100000000100200300400500600700800900a00b00c00d00e00f01001101201301401500000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 18 "" 16384 7661
#last_grid gridRef17x659 runRef17x659

namespace Ref17x659
def rule := Lift.literal 238 [15, 32, 49, 66, 83, 105, 106, 108, 110, 111, 112, 118, 119, 122, 123, 124, 125, 127, 128, 129, 130, 131, 133, 135, 136, 138, 139, 140, 141, 142, 144, 146, 148, 149, 150, 153, 161, 162, 164, 168, 172, 173, 174, 176, 177, 178, 181, 182, 183, 185, 187, 189, 191, 193, 194, 196, 197, 198, 200, 206, 207, 208, 213, 215, 217, 218, 219, 220, 222, 223, 224, 225, 226, 228, 230, 234]
def split : Second.Split 15 := ⟨2,13,3,10,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,23),.west⟩
def schedule := 0x1001101201300000100200300000100000100000000000000000100000000000000100000100000100200300400000000000100200300400500000100000000000100000000100000100000100000100000100000000000100200000000000100000000000100200300000100200300000100000000100200300400500600700000100200000000000100000100000100000000000000000100000000100000100000000000000000100000000000000100200000000100200300400500000000000100000100000000100200300400500600700800900a00b00c00d00e00f01001101201301401500000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[15, 32, 49, 66, 83, 105, 106, 108, 110, 111, 112, 118, 119, 122, 123, 124, 125, 127, 128, 129, 130, 131, 133, 135, 136, 138, 139, 140, 141, 142, 144, 146, 148, 149, 150, 153, 161, 162, 164, 168, 172, 173, 174, 176, 177, 178, 181, 182, 183, 185, 187, 189, 191, 193, 194, 196, 197, 198, 200, 206, 207, 208, 213, 215, 217, 218, 219, 220, 222, 223, 224, 225, 226, 228, 230, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=238) (rs:=[15, 32, 49, 66, 83, 105, 106, 108, 110, 111, 112, 118, 119, 122, 123, 124, 125, 127, 128, 129, 130, 131, 133, 135, 136, 138, 139, 140, 141, 142, 144, 146, 148, 149, 150, 153, 161, 162, 164, 168, 172, 173, 174, 176, 177, 178, 181, 182, 183, 185, 187, 189, 191, 193, 194, 196, 197, 198, 200, 206, 207, 208, 213, 215, 217, 218, 219, 220, 222, 223, 224, 225, 226, 228, 230, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 7661 (start 18) gridRef17x659 := runRef17x659

theorem grid : Lift.gate 239 15 18 frame split 67018
    (Carrier.stop 239 schedule gridRef17x659) = true := by decide +kernel

theorem entered : Lift.Entry rule 67018 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,33,46⟩ 238 18 67018
    (Carrier.stop 239 schedule gridRef17x659) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67018 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67018 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 105, 106, 108, 110, 111, 112, 118, 119, 122, 123, 124, 125, 127, 128, 129, 130, 131, 133, 135, 136, 138, 139, 140, 141, 142, 144, 146, 148, 149, 150, 153, 161, 162, 164, 168, 172, 173, 174, 176, 177, 178, 181, 182, 183, 185, 187, 189, 191, 193, 194, 196, 197, 198, 200, 206, 207, 208, 213, 215, 217, 218, 219, 220, 222, 223, 224, 225, 226, 228, 230, 234]

theorem transferred : RawEntry witness split 67018 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67018 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67018 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=67018) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67018+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=67018) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67018 frame ∧
      Highway (fun i => orbit v (67018+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x659
