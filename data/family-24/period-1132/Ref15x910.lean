import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x910 219 0xe00000100000100000100000100200000000100000000000000100000000000000000000100000000100000000100200000100000100200000000100000000100200000000100000000100000100200300400000000000100000100200000000100200300400000000000000000000000100200300400500000100200000100200300000000100200300000100000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 8617
#last_grid gridRef15x910 runRef15x910

namespace Ref15x910
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 130, 131, 135, 138, 144, 145, 146, 147, 148, 149, 150, 155, 156, 159, 161, 162, 163, 168, 170, 171, 173, 174, 177, 178, 180, 181, 184, 186, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 202, 203, 204, 205, 207, 208, 211, 213, 215, 217]
def split : Second.Split 13 := ⟨5,6,13,5,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100000100000100000100200000000100000000000000100000000000000000000100000000100000000100200000100000100200000000100000000100200000000100000000100000100200300400000000000100000100200000000100200300400000000000000000000000100200300400500000100200000100200300000000100200300000100000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 130, 131, 135, 138, 144, 145, 146, 147, 148, 149, 150, 155, 156, 159, 161, 162, 163, 168, 170, 171, 173, 174, 177, 178, 180, 181, 184, 186, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 202, 203, 204, 205, 207, 208, 211, 213, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 130, 131, 135, 138, 144, 145, 146, 147, 148, 149, 150, 155, 156, 159, 161, 162, 163, 168, 170, 171, 173, 174, 177, 178, 180, 181, 184, 186, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 202, 203, 204, 205, 207, 208, 211, 213, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 8617 (start 21) gridRef15x910 := runRef15x910

theorem grid : Lift.gate 219 14 21 frame split 90387
    (Carrier.stop 219 schedule gridRef15x910) = true := by decide +kernel

theorem entered : Lift.Entry rule 90387 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,57,39⟩ 218 21 90387
    (Carrier.stop 219 schedule gridRef15x910) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90387 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90387 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 130, 131, 135, 138, 144, 145, 146, 147, 148, 149, 150, 155, 156, 159, 161, 162, 163, 168, 170, 171, 173, 174, 177, 178, 180, 181, 184, 186, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 202, 203, 204, 205, 207, 208, 211, 213, 215, 217]

theorem transferred : RawEntry witness split 90387 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90387 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90387 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=90387) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90387+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=90387) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90387 frame ∧
      Highway (fun i => orbit v (90387+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x910
