import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x294 199 0xe00f01001100000000000100200000100200300400500600700800000000000100200000000000000100000000100000100200300400000000100000100200000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 6003
#last_grid gridRef15x294 runRef15x294

namespace Ref15x294
def rule := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 159, 161, 162, 167, 169, 170, 172, 173, 174, 175, 178, 179, 180, 189, 192, 193, 194]
def split : Second.Split 13 := ⟨9,2,13,1,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xe00f01001100000000000100200000100200300400500600700800000000000100200000000000000100000000100000100200300400000000100000100200000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 159, 161, 162, 167, 169, 170, 172, 173, 174, 175, 178, 179, 180, 189, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 159, 161, 162, 167, 169, 170, 172, 173, 174, 175, 178, 179, 180, 189, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 6003 (start 16) gridRef15x294 := runRef15x294

theorem grid : Lift.gate 199 13 16 frame split 52975
    (Carrier.stop 199 schedule gridRef15x294) = true := by decide +kernel

theorem entered : Lift.Entry rule 52975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,34,37⟩ 198 16 52975
    (Carrier.stop 199 schedule gridRef15x294) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52975 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 159, 161, 162, 167, 169, 170, 172, 173, 174, 175, 178, 179, 180, 189, 192, 193, 194]

theorem transferred : RawEntry witness split 52975 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52975 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52975+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52975 frame ∧
      Highway (fun i => orbit v (52975+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x294
