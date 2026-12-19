import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x766 215 0xf01001100000100000100000000100200300400000000000000100200300000000000000100200300000000000100000100000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 12612
#last_grid gridRef16x766 runRef16x766

namespace Ref16x766
def rule := Lift.literal 214 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 191, 192, 193, 194, 198, 199, 200, 201, 206, 207, 209, 211]
def split : Second.Split 14 := ⟨8,0,13,3,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,29),.north⟩
def schedule := 0xf01001100000100000100000000100200300400000000000000100200300000000000000100200300000000000100000100000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 191, 192, 193, 194, 198, 199, 200, 201, 206, 207, 209, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=214) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 191, 192, 193, 194, 198, 199, 200, 201, 206, 207, 209, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 12612 (start 25) gridRef16x766 := runRef16x766

theorem grid : Lift.gate 215 14 25 frame split 111599
    (Carrier.stop 215 schedule gridRef16x766) = true := by decide +kernel

theorem entered : Lift.Entry rule 111599 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,53,47⟩ 214 25 111599
    (Carrier.stop 215 schedule gridRef16x766) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111599 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111599 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 191, 192, 193, 194, 198, 199, 200, 201, 206, 207, 209, 211]

theorem transferred : RawEntry witness split 111599 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111599 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111599 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=111599) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111599+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=111599) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111599 frame ∧
      Highway (fun i => orbit v (111599+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x766
