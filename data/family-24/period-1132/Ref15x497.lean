import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x497 228 0xe00000100200300400500600000100000000000000100200000000100000000100000100200000000100200000100000000100000100200000000100000100200000000000000100200000000100000100200300400500000000000000100200300000000100000100000100000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 11526
#last_grid gridRef15x497 runRef15x497

namespace Ref15x497
def rule := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 175, 177, 178, 181, 182, 183, 184, 187, 189, 190, 193, 195, 196, 198, 201, 202, 205, 207, 208, 210, 211, 214, 215, 216, 217, 219, 226]
def split : Second.Split 13 := ⟨8,0,6,2,11,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00000100200300400500600000100000000000000100200000000100000000100000100200000000100200000100000000100000100200000000100000100200000000000000100200000000100000100200300400500000000000000100200300000000100000100000100000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 175, 177, 178, 181, 182, 183, 184, 187, 189, 190, 193, 195, 196, 198, 201, 202, 205, 207, 208, 210, 211, 214, 215, 216, 217, 219, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 175, 177, 178, 181, 182, 183, 184, 187, 189, 190, 193, 195, 196, 198, 201, 202, 205, 207, 208, 210, 211, 214, 215, 216, 217, 219, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 11526 (start 22) gridRef15x497 := runRef15x497

theorem grid : Lift.gate 228 13 22 frame split 70157
    (Carrier.stop 228 schedule gridRef15x497) = true := by decide +kernel

theorem entered : Lift.Entry rule 70157 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,37,40⟩ 227 22 70157
    (Carrier.stop 228 schedule gridRef15x497) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70157 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70157 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 175, 177, 178, 181, 182, 183, 184, 187, 189, 190, 193, 195, 196, 198, 201, 202, 205, 207, 208, 210, 211, 214, 215, 216, 217, 219, 226]

theorem transferred : RawEntry witness split 70157 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70157 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70157 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70157) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70157+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70157) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70157 frame ∧
      Highway (fun i => orbit v (70157+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x497
