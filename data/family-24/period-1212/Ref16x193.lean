import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x193 204 0xf00000000100000100200300000100000100000000000100000000100000000100200300000000000100200300000000000100200300400500000000000100000100200300400000000000100200000100000000100000100200000000100200300000100200300400500600700800900a00000000000100000000100200300400500000000000100000000000000000000000100000000100000000100200000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 5811
#last_grid gridRef16x193 runRef16x193

namespace Ref16x193
def rule := Lift.literal 203 [14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 171, 172, 173, 177, 178, 179, 183, 184, 186, 187, 189, 190, 191, 193, 195, 199, 201, 202]
def split : Second.Split 14 := ⟨11,0,1,0,12,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xf00000000100000100200300000100000100000000000100000000100000000100200300000000000100200300000000000100200300400500000000000100000100200300400000000000100200000100000000100000100200000000100200300000100200300400500600700800900a00000000000100000000100200300400500000000000100000000000000000000000100000000100000000100200000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 171, 172, 173, 177, 178, 179, 183, 184, 186, 187, 189, 190, 191, 193, 195, 199, 201, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=203) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 171, 172, 173, 177, 178, 179, 183, 184, 186, 187, 189, 190, 191, 193, 195, 199, 201, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 5811 (start 24) gridRef16x193 := runRef16x193

theorem grid : Lift.gate 204 13 24 frame split 54895
    (Carrier.stop 204 schedule gridRef16x193) = true := by decide +kernel

theorem entered : Lift.Entry rule 54895 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,35,39⟩ 203 24 54895
    (Carrier.stop 204 schedule gridRef16x193) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54895 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54895 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 171, 172, 173, 177, 178, 179, 183, 184, 186, 187, 189, 190, 191, 193, 195, 199, 201, 202]

theorem transferred : RawEntry witness split 54895 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54895 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54895 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=54895) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54895+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=54895) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54895 frame ∧
      Highway (fun i => orbit v (54895+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x193
