import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x918 230 0x1001101200000100200300000000000000000000000000000100200300400500000000100000100000000000100000000100000100200000000000000100200000000000100200000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 15265
#last_grid gridRef17x918 runRef17x918

namespace Ref17x918
def rule := Lift.literal 229 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 185, 186, 187, 190, 191, 192, 193, 196, 198, 199, 201, 202, 203, 205, 207, 208, 214, 215, 216, 217, 218, 219, 220, 221, 222, 226]
def split : Second.Split 15 := ⟨4,1,6,8,12,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1001101200000100200300000000000000000000000000000100200300400500000000100000100000000000100000000100000100200000000000000100200000000000100200000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 185, 186, 187, 190, 191, 192, 193, 196, 198, 199, 201, 202, 203, 205, 207, 208, 214, 215, 216, 217, 218, 219, 220, 221, 222, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=229) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 185, 186, 187, 190, 191, 192, 193, 196, 198, 199, 201, 202, 203, 205, 207, 208, 214, 215, 216, 217, 218, 219, 220, 221, 222, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 15265 (start 21) gridRef17x918 := runRef17x918

theorem grid : Lift.gate 230 13 21 frame split 109219
    (Carrier.stop 230 schedule gridRef17x918) = true := by decide +kernel

theorem entered : Lift.Entry rule 109219 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,40,52⟩ 229 21 109219
    (Carrier.stop 230 schedule gridRef17x918) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109219 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109219 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 185, 186, 187, 190, 191, 192, 193, 196, 198, 199, 201, 202, 203, 205, 207, 208, 214, 215, 216, 217, 218, 219, 220, 221, 222, 226]

theorem transferred : RawEntry witness split 109219 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109219 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109219 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=109219) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109219+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=109219) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109219 frame ∧
      Highway (fun i => orbit v (109219+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x918
