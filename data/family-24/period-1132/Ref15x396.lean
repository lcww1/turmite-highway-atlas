import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x396 235 0xe00000100000100000100200000100200300000100000000100200000000100000000000100200300000100200300400500600700800900000100000000000100200000000100000100200300000000000100200300400000100000000000000100000000000000000100200300400500000000100000000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 11859
#last_grid gridRef15x396 runRef15x396

namespace Ref15x396
def rule := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 207, 211, 212, 213, 215, 216, 219, 220, 222, 226, 229, 231, 233]
def split : Second.Split 13 := ⟨2,4,4,8,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xe00000100000100000100200000100200300000100000000100200000000100000000000100200300000100200300400500600700800900000100000000000100200000000100000100200300000000000100200300400000100000000000000100000000000000000100200300400500000000100000000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 207, 211, 212, 213, 215, 216, 219, 220, 222, 226, 229, 231, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 207, 211, 212, 213, 215, 216, 219, 220, 222, 226, 229, 231, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 11859 (start 18) gridRef15x396 := runRef15x396

theorem grid : Lift.gate 235 13 18 frame split 77707
    (Carrier.stop 235 schedule gridRef15x396) = true := by decide +kernel

theorem entered : Lift.Entry rule 77707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,42,37⟩ 234 18 77707
    (Carrier.stop 235 schedule gridRef15x396) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77707 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 207, 211, 212, 213, 215, 216, 219, 220, 222, 226, 229, 231, 233]

theorem transferred : RawEntry witness split 77707 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77707 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=77707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77707+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=77707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77707 frame ∧
      Highway (fun i => orbit v (77707+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x396
