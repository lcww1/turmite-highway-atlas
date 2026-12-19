import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x877 219 0xe00f00000000100000100000000100200000100000100000000100000100000100200000000100000100200300000000100200300000100200300000100200300400500000100200300000000100200000000100000100000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 8151
#last_grid gridRef15x877 runRef15x877

namespace Ref15x877
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 168, 169, 173, 179, 183, 187, 188, 192, 194, 195, 198, 200, 202, 203, 205, 207, 210, 211, 213, 215, 216]
def split : Second.Split 13 := ⟨5,9,4,5,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000000100000100000000100200000100000100000000100000100000100200000000100000100200300000000100200300000100200300000100200300400500000100200300000000100200000000100000100000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 168, 169, 173, 179, 183, 187, 188, 192, 194, 195, 198, 200, 202, 203, 205, 207, 210, 211, 213, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 168, 169, 173, 179, 183, 187, 188, 192, 194, 195, 198, 200, 202, 203, 205, 207, 210, 211, 213, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 8151 (start 15) gridRef15x877 := runRef15x877

theorem grid : Lift.gate 219 13 15 frame split 57431
    (Carrier.stop 219 schedule gridRef15x877) = true := by decide +kernel

theorem entered : Lift.Entry rule 57431 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,37,33⟩ 218 15 57431
    (Carrier.stop 219 schedule gridRef15x877) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57431 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57431 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 168, 169, 173, 179, 183, 187, 188, 192, 194, 195, 198, 200, 202, 203, 205, 207, 210, 211, 213, 215, 216]

theorem transferred : RawEntry witness split 57431 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57431 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57431 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57431) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57431+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57431) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57431 frame ∧
      Highway (fun i => orbit v (57431+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x877
