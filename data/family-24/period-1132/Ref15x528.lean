import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x528 214 0xe00000000100200300000100200000000000100000000100200300400000000100000100200300400500000000000000100000000000000100000100000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 7431
#last_grid gridRef15x528 runRef15x528

namespace Ref15x528
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 180, 182, 183, 184, 185, 191, 193, 194, 199, 200, 202, 203, 204, 207, 211, 212]
def split : Second.Split 13 := ⟨3,1,10,7,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100200300000100200000000000100000000100200300400000000100000100200300400500000000000000100000000000000100000100000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 180, 182, 183, 184, 185, 191, 193, 194, 199, 200, 202, 203, 204, 207, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 180, 182, 183, 184, 185, 191, 193, 194, 199, 200, 202, 203, 204, 207, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 7431 (start 23) gridRef15x528 := runRef15x528

theorem grid : Lift.gate 214 13 23 frame split 55747
    (Carrier.stop 214 schedule gridRef15x528) = true := by decide +kernel

theorem entered : Lift.Entry rule 55747 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,36,38⟩ 213 23 55747
    (Carrier.stop 214 schedule gridRef15x528) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55747 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55747 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 180, 182, 183, 184, 185, 191, 193, 194, 199, 200, 202, 203, 204, 207, 211, 212]

theorem transferred : RawEntry witness split 55747 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55747 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55747 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=55747) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55747+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=55747) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55747 frame ∧
      Highway (fun i => orbit v (55747+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x528
