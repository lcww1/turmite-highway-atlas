import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x379 201 0xe00000000000000000100000100000100200000100000100000000100000100200300000100000000000000000000100200000000100000000100200000100200000000000100200300000100000000100000000000100000000100000100000000000000100000100200000000100000000000100000100000000000100000000100000100000100200000100000100200000100200000100000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 6105
#last_grid gridRef15x379 runRef15x379

namespace Ref15x379
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 191, 193, 195, 196, 197, 198, 199]
def split : Second.Split 13 := ⟨2,3,1,8,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,1),.west⟩
def schedule := 0xe00000000000000000100000100000100200000100000100000000100000100200300000100000000000000000000100200000000100000000100200000100200000000000100200300000100000000100000000000100000000100000100000000000000100000100200000000100000000000100000100000000000100000000100000100000100200000100000100200000100200000100000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 191, 193, 195, 196, 197, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 191, 193, 195, 196, 197, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 6105 (start 20) gridRef15x379 := runRef15x379

theorem grid : Lift.gate 201 27 20 frame split 50306
    (Carrier.stop 201 schedule gridRef15x379) = true := by decide +kernel

theorem entered : Lift.Entry rule 50306 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,33,36⟩ 200 20 50306
    (Carrier.stop 201 schedule gridRef15x379) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50306 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50306 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [13, 28, 43, 58, 73, 90, 92, 93, 98, 100, 103, 106, 108, 111, 113, 115, 116, 118, 119, 120, 122, 124, 125, 126, 128, 129, 132, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 149, 151, 155, 156, 157, 160, 163, 164, 166, 167, 170, 171, 172, 173, 174, 175, 177, 181, 183, 184, 186, 188, 191, 193, 195, 196, 197, 198, 199]

theorem transferred : RawEntry witness split 50306 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50306 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50306 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50306) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50306+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50306) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50306 frame ∧
      Highway (fun i => orbit v (50306+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x379
