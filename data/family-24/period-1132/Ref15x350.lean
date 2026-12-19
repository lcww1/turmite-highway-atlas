import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x350 214 0xe00000100000100000000000100200300000100000100000100200300400000100200000100200300000100200000000000000000100200300000000100200000100000000100200300000000100200300400500000000000000100200000000000000000000100200300000100200300000000100200300000100200000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 28 "" 16384 11379
#last_grid gridRef15x350 runRef15x350

namespace Ref15x350
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 186, 190, 193, 198, 200, 202, 206, 207, 208, 210, 212]
def split : Second.Split 13 := ⟨2,1,0,8,10,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-10),.east⟩
def schedule := 0xe00000100000100000000000100200300000100000100000100200300400000100200000100200300000100200000000000000000100200300000000100200000100000000100200300000000100200300400500000000000000100200000000000000000000100200300000100200300000000100200300000100200000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 186, 190, 193, 198, 200, 202, 206, 207, 208, 210, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 186, 190, 193, 198, 200, 202, 206, 207, 208, 210, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 11379 (start 28) gridRef15x350 := runRef15x350

theorem grid : Lift.gate 214 28 28 frame split 91028
    (Carrier.stop 214 schedule gridRef15x350) = true := by decide +kernel

theorem entered : Lift.Entry rule 91028 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-26,44,56⟩ 213 28 91028
    (Carrier.stop 214 schedule gridRef15x350) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91028 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91028 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 92, 93, 96, 98, 100, 103, 104, 105, 106, 107, 109, 110, 114, 115, 116, 117, 122, 123, 125, 126, 127, 128, 130, 133, 137, 138, 142, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 163, 164, 168, 169, 171, 174, 175, 179, 180, 181, 182, 183, 186, 190, 193, 198, 200, 202, 206, 207, 208, 210, 212]

theorem transferred : RawEntry witness split 91028 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91028 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91028 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=91028) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91028+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=91028) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91028 frame ∧
      Highway (fun i => orbit v (91028+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x350
