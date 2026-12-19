import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x601 226 0xf00000000000100200000100200300400500600000100200300000000100000000100000000000000000000100000100000000100000100200000000000100000100000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 16681
#last_grid gridRef16x601 runRef16x601

namespace Ref16x601
def rule := Lift.literal 225 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 190, 192, 193, 195, 197, 198, 199, 200, 201, 202, 204, 205, 207, 208, 212, 219, 222, 223, 224]
def split : Second.Split 14 := ⟨3,1,1,8,11,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,30),.north⟩
def schedule := 0xf00000000000100200000100200300400500600000100200300000000100000000100000000000000000000100000100000000100000100200000000000100000100000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 190, 192, 193, 195, 197, 198, 199, 200, 201, 202, 204, 205, 207, 208, 212, 219, 222, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=225) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 190, 192, 193, 195, 197, 198, 199, 200, 201, 202, 204, 205, 207, 208, 212, 219, 222, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 16681 (start 30) gridRef16x601 := runRef16x601

theorem grid : Lift.gate 226 13 30 frame split 131409
    (Carrier.stop 226 schedule gridRef16x601) = true := by decide +kernel

theorem entered : Lift.Entry rule 131409 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-14,60,46⟩ 225 30 131409
    (Carrier.stop 226 schedule gridRef16x601) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 131409 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 131409 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 183, 185, 186, 187, 190, 192, 193, 195, 197, 198, 199, 200, 201, 202, 204, 205, 207, 208, 212, 219, 222, 223, 224]

theorem transferred : RawEntry witness split 131409 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 131409 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 131409 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=131409) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (131409+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=131409) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 131409 frame ∧
      Highway (fun i => orbit v (131409+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x601
