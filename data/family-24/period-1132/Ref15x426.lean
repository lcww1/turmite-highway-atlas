import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x426 231 0xe00000100200300000000000000000000000100200000000000000000000000000100000000100000100200000000000100000100200000000100000000100000000100000000100000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 9109
#last_grid gridRef15x426 runRef15x426

namespace Ref15x426
def rule := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 197, 199, 200, 201, 204, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220, 221, 222, 223, 224, 225, 229]
def split : Second.Split 13 := ⟨2,6,6,8,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200300000000000000000000000100200000000000000000000000000100000000100000100200000000000100000100200000000100000000100000000100000000100000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 197, 199, 200, 201, 204, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220, 221, 222, 223, 224, 225, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 197, 199, 200, 201, 204, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220, 221, 222, 223, 224, 225, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 9109 (start 23) gridRef15x426 := runRef15x426

theorem grid : Lift.gate 231 13 23 frame split 61467
    (Carrier.stop 231 schedule gridRef15x426) = true := by decide +kernel

theorem entered : Lift.Entry rule 61467 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,36,36⟩ 230 23 61467
    (Carrier.stop 231 schedule gridRef15x426) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61467 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61467 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 197, 199, 200, 201, 204, 206, 207, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220, 221, 222, 223, 224, 225, 229]

theorem transferred : RawEntry witness split 61467 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61467 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61467 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61467) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61467+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61467) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61467 frame ∧
      Highway (fun i => orbit v (61467+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x426
