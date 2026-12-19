import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x524 232 0xe00f00000000100000100000000000000100200000100000100000100000000100200000000100000000000000000100000100200300000100000100200300000000000100000000100000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 29 "" 16384 8591
#last_grid gridRef15x524 runRef15x524

namespace Ref15x524
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 189, 193, 195, 199, 201, 202, 203, 204, 205, 207, 208, 211, 212, 214, 216, 218, 221, 222, 223, 224, 226, 228, 229]
def split : Second.Split 13 := ⟨3,1,6,7,10,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xe00f00000000100000100000000000000100200000100000100000100000000100200000000100000000000000000100000100200300000100000100200300000000000100000000100000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 189, 193, 195, 199, 201, 202, 203, 204, 205, 207, 208, 211, 212, 214, 216, 218, 221, 222, 223, 224, 226, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 189, 193, 195, 199, 201, 202, 203, 204, 205, 207, 208, 211, 212, 214, 216, 218, 221, 222, 223, 224, 226, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 8591 (start 29) gridRef15x524 := runRef15x524

theorem grid : Lift.gate 232 13 29 frame split 65323
    (Carrier.stop 232 schedule gridRef15x524) = true := by decide +kernel

theorem entered : Lift.Entry rule 65323 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-16,43,40⟩ 231 29 65323
    (Carrier.stop 232 schedule gridRef15x524) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65323 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65323 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 189, 193, 195, 199, 201, 202, 203, 204, 205, 207, 208, 211, 212, 214, 216, 218, 221, 222, 223, 224, 226, 228, 229]

theorem transferred : RawEntry witness split 65323 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65323 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65323 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65323) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65323+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65323) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65323 frame ∧
      Highway (fun i => orbit v (65323+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x524
