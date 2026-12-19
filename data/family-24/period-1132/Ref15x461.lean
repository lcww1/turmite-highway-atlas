import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x461 232 0xe00000100000000000100000100000000000000000000000000100000100000100200000000000000000000100000000100000000100200300000100200300400500000100000000000000100000000000100000000000100000000100200300000000000100200000100200000000100000100200300400500600700800000100200000100000100200000000100200000000000100000100200300000000000100200300000100000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 4932
#last_grid gridRef15x461 runRef15x461

namespace Ref15x461
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 121, 125, 126, 127, 131, 133, 134, 135, 138, 139, 142, 144, 147, 156, 158, 159, 162, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 180, 182, 183, 184, 185, 187, 193, 197, 198, 200, 201, 203, 204, 205, 206, 207, 208, 211, 213, 215, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 228, 230]
def split : Second.Split 13 := ⟨8,3,0,2,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00000100000000000100000100000000000000000000000000100000100000100200000000000000000000100000000100000000100200300000100200300400500000100000000000000100000000000100000000000100000000100200300000000000100200000100200000000100000100200300400500600700800000100200000100000100200000000100200000000000100000100200300000000000100200300000100000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 121, 125, 126, 127, 131, 133, 134, 135, 138, 139, 142, 144, 147, 156, 158, 159, 162, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 180, 182, 183, 184, 185, 187, 193, 197, 198, 200, 201, 203, 204, 205, 206, 207, 208, 211, 213, 215, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 228, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 121, 125, 126, 127, 131, 133, 134, 135, 138, 139, 142, 144, 147, 156, 158, 159, 162, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 180, 182, 183, 184, 185, 187, 193, 197, 198, 200, 201, 203, 204, 205, 206, 207, 208, 211, 213, 215, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 228, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 4932 (start 12) gridRef15x461 := runRef15x461

theorem grid : Lift.gate 232 14 12 frame split 52933
    (Carrier.stop 232 schedule gridRef15x461) = true := by decide +kernel

theorem entered : Lift.Entry rule 52933 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-22,34,38⟩ 231 12 52933
    (Carrier.stop 232 schedule gridRef15x461) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52933 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52933 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 121, 125, 126, 127, 131, 133, 134, 135, 138, 139, 142, 144, 147, 156, 158, 159, 162, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 180, 182, 183, 184, 185, 187, 193, 197, 198, 200, 201, 203, 204, 205, 206, 207, 208, 211, 213, 215, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 228, 230]

theorem transferred : RawEntry witness split 52933 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52933 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52933 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52933) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52933+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52933) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52933 frame ∧
      Highway (fun i => orbit v (52933+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x461
