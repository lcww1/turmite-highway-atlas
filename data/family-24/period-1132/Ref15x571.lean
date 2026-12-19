import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x571 218 0xe00000100200000000100200300000000000000000000100200300400500600700800900000000000000100000000100200000100000100200000100200000100200000100200000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 11431
#last_grid gridRef15x571 runRef15x571

namespace Ref15x571
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 203, 204, 205, 206, 207, 208, 212, 213, 216]
def split : Second.Split 13 := ⟨7,7,2,3,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100200000000100200300000000000000000000100200300400500600700800900000000000000100000000100200000100000100200000100200000100200000100200000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 203, 204, 205, 206, 207, 208, 212, 213, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 203, 204, 205, 206, 207, 208, 212, 213, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 11431 (start 19) gridRef15x571 := runRef15x571

theorem grid : Lift.gate 218 19 19 frame split 85579
    (Carrier.stop 218 schedule gridRef15x571) = true := by decide +kernel

theorem entered : Lift.Entry rule 85579 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,37,49⟩ 217 19 85579
    (Carrier.stop 218 schedule gridRef15x571) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85579 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85579 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 203, 204, 205, 206, 207, 208, 212, 213, 216]

theorem transferred : RawEntry witness split 85579 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85579 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85579 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85579) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85579+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85579) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85579 frame ∧
      Highway (fun i => orbit v (85579+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x571
