import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x868 215 0xf00000100200000000000100000000000100200300400500000000100000000000100200000100200000100000000100000100200300000000000000100200300000100000000100000000000000100000000000000100000000100000100000100200300000000000000100200000100200300000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 6129
#last_grid gridRef16x868 runRef16x868

namespace Ref16x868
def rule := Lift.literal 214 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 171, 175, 176, 177, 178, 182, 184, 185, 187, 190, 193, 194, 195, 197, 198, 204, 205, 206, 208, 209, 210, 213]
def split : Second.Split 14 := ⟨4,5,13,7,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xf00000100200000000000100000000000100200300400500000000100000000000100200000100200000100000000100000100200300000000000000100200300000100000000100000000000000100000000000000100000000100000100000100200300000000000000100200000100200300000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 171, 175, 176, 177, 178, 182, 184, 185, 187, 190, 193, 194, 195, 197, 198, 204, 205, 206, 208, 209, 210, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 171, 175, 176, 177, 178, 182, 184, 185, 187, 190, 193, 194, 195, 197, 198, 204, 205, 206, 208, 209, 210, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 6129 (start 18) gridRef16x868 := runRef16x868

theorem grid : Lift.gate 215 13 18 frame split 59747
    (Carrier.stop 215 schedule gridRef16x868) = true := by decide +kernel

theorem entered : Lift.Entry rule 59747 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-22,35,44⟩ 214 18 59747
    (Carrier.stop 215 schedule gridRef16x868) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59747 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59747 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 159, 160, 161, 163, 164, 165, 166, 168, 169, 171, 175, 176, 177, 178, 182, 184, 185, 187, 190, 193, 194, 195, 197, 198, 204, 205, 206, 208, 209, 210, 213]

theorem transferred : RawEntry witness split 59747 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59747 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59747 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=59747) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59747+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=59747) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59747 frame ∧
      Highway (fun i => orbit v (59747+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x868
