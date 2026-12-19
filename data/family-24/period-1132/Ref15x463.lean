import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x463 203 0xe00000000000000000000000000100200000000000000100000100000000100000100200300000100000000000000000000100200000000100000000100200000100200000000000100200300000100000000100000000000100000000100000100000000000000100000100200000000100000000000100000100000000000100000000100000100000100200000100000100200000100200000100000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 5761
#last_grid gridRef15x463 runRef15x463

namespace Ref15x463
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 189, 190, 191, 194, 195, 196, 197, 198, 199, 200, 201]
def split : Second.Split 13 := ⟨2,9,1,8,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,1),.west⟩
def schedule := 0xe00000000000000000000000000100200000000000000100000100000000100000100200300000100000000000000000000100200000000100000000100200000100200000000000100200300000100000000100000000000100000000100000100000000000000100000100200000000100000000000100000100000000000100000000100000100000100200000100000100200000100200000100000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 189, 190, 191, 194, 195, 196, 197, 198, 199, 200, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 189, 190, 191, 194, 195, 196, 197, 198, 199, 200, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 5761 (start 20) gridRef15x463 := runRef15x463

theorem grid : Lift.gate 203 27 20 frame split 47930
    (Carrier.stop 203 schedule gridRef15x463) = true := by decide +kernel

theorem entered : Lift.Entry rule 47930 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,32,35⟩ 202 20 47930
    (Carrier.stop 203 schedule gridRef15x463) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47930 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47930 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 189, 190, 191, 194, 195, 196, 197, 198, 199, 200, 201]

theorem transferred : RawEntry witness split 47930 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47930 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47930 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47930) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47930+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47930) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47930 frame ∧
      Highway (fun i => orbit v (47930+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x463
