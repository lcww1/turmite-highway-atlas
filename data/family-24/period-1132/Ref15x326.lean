import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x326 211 0xe00f01000000000000100200000000000100200300400500000100200000100000000000000000000100000100000100000100200300400000100200300400500000100200000000000000100000100000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 9562
#last_grid gridRef15x326 runRef15x326

namespace Ref15x326
def rule := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 159, 161, 162, 163, 164, 167, 173, 178, 180, 182, 184, 185, 186, 187, 188, 189, 191, 194, 200, 201, 202, 205, 206, 207]
def split : Second.Split 13 := ⟨9,0,9,1,11,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f01000000000000100200000000000100200300400500000100200000100000000000000000000100000100000100000100200300400000100200300400500000100200000000000000100000100000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 159, 161, 162, 163, 164, 167, 173, 178, 180, 182, 184, 185, 186, 187, 188, 189, 191, 194, 200, 201, 202, 205, 206, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=210) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 159, 161, 162, 163, 164, 167, 173, 178, 180, 182, 184, 185, 186, 187, 188, 189, 191, 194, 200, 201, 202, 205, 206, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 9562 (start 19) gridRef15x326 := runRef15x326

theorem grid : Lift.gate 211 13 19 frame split 71089
    (Carrier.stop 211 schedule gridRef15x326) = true := by decide +kernel

theorem entered : Lift.Entry rule 71089 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,41,40⟩ 210 19 71089
    (Carrier.stop 211 schedule gridRef15x326) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71089 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71089 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 159, 161, 162, 163, 164, 167, 173, 178, 180, 182, 184, 185, 186, 187, 188, 189, 191, 194, 200, 201, 202, 205, 206, 207]

theorem transferred : RawEntry witness split 71089 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71089 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71089 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=71089) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71089+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=71089) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71089 frame ∧
      Highway (fun i => orbit v (71089+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x326
