import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x900 230 0xe00f00000000000000000100200300000100200000100200300400500600700000100200300400000100000000100200000100000000000100000100200300000100000100000100200300400500000000000100200300400500000100000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 19632
#last_grid gridRef15x900 runRef15x900

namespace Ref15x900
def rule := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 208, 216, 219, 223, 224, 225, 226, 227]
def split : Second.Split 13 := ⟨5,7,9,5,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-22),.south⟩
def schedule := 0xe00f00000000000000000100200300000100200000100200300400500600700000100200300400000100000000100200000100000000000100000100200300000100000100000100200300400500000000000100200300400500000100000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 208, 216, 219, 223, 224, 225, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=229) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 208, 216, 219, 223, 224, 225, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 19632 (start 19) gridRef15x900 := runRef15x900

theorem grid : Lift.gate 230 14 19 frame split 119057
    (Carrier.stop 230 schedule gridRef15x900) = true := by decide +kernel

theorem entered : Lift.Entry rule 119057 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-24,41,55⟩ 229 19 119057
    (Carrier.stop 230 schedule gridRef15x900) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119057 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119057 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 208, 216, 219, 223, 224, 225, 226, 227]

theorem transferred : RawEntry witness split 119057 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119057 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119057 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=119057) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119057+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=119057) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119057 frame ∧
      Highway (fun i => orbit v (119057+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x900
