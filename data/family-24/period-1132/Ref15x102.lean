import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x102 208 0xe00f00000100000000000000000100200300400000000000000100200300400500600000100200000100200000000100000100200300000100200300400500000100000100000000000000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 10392
#last_grid gridRef15x102 runRef15x102

namespace Ref15x102
def rule := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 163, 165, 171, 175, 177, 178, 181, 184, 191, 192, 193, 194, 199, 200, 201, 202, 203, 205]
def split : Second.Split 13 := ⟨10,4,9,0,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00f00000100000000000000000100200300400000000000000100200300400500600000100200000100200000000100000100200300000100200300400500000100000100000000000000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 163, 165, 171, 175, 177, 178, 181, 184, 191, 192, 193, 194, 199, 200, 201, 202, 203, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 163, 165, 171, 175, 177, 178, 181, 184, 191, 192, 193, 194, 199, 200, 201, 202, 203, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 10392 (start 15) gridRef15x102 := runRef15x102

theorem grid : Lift.gate 208 13 15 frame split 74965
    (Carrier.stop 208 schedule gridRef15x102) = true := by decide +kernel

theorem entered : Lift.Entry rule 74965 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,42,43⟩ 207 15 74965
    (Carrier.stop 208 schedule gridRef15x102) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74965 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74965 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 163, 165, 171, 175, 177, 178, 181, 184, 191, 192, 193, 194, 199, 200, 201, 202, 203, 205]

theorem transferred : RawEntry witness split 74965 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74965 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74965 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74965) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74965+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74965) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74965 frame ∧
      Highway (fun i => orbit v (74965+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x102
