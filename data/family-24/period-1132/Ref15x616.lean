import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x616 213 0xe00000100200000000100200000100200300400000000000000100000100200000100200000100200000100000100000000100000000100200300000000000100200000000000000100200300000100200000000100000100200300400000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 7215
#last_grid gridRef15x616 runRef15x616

namespace Ref15x616
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 155, 157, 158, 161, 165, 166, 167, 168, 171, 172, 173, 177, 178, 180, 181, 183, 185, 188, 191, 194, 196, 197, 198, 199, 204, 207, 208, 211]
def split : Second.Split 13 := ⟨7,3,13,3,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200000000100200000100200300400000000000000100000100200000100200000100200000100000100000000100000000100200300000000000100200000000000000100200300000100200000000100000100200300400000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 155, 157, 158, 161, 165, 166, 167, 168, 171, 172, 173, 177, 178, 180, 181, 183, 185, 188, 191, 194, 196, 197, 198, 199, 204, 207, 208, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 155, 157, 158, 161, 165, 166, 167, 168, 171, 172, 173, 177, 178, 180, 181, 183, 185, 188, 191, 194, 196, 197, 198, 199, 204, 207, 208, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 7215 (start 19) gridRef15x616 := runRef15x616

theorem grid : Lift.gate 213 13 19 frame split 65551
    (Carrier.stop 213 schedule gridRef15x616) = true := by decide +kernel

theorem entered : Lift.Entry rule 65551 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,38,40⟩ 212 19 65551
    (Carrier.stop 213 schedule gridRef15x616) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65551 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65551 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 155, 157, 158, 161, 165, 166, 167, 168, 171, 172, 173, 177, 178, 180, 181, 183, 185, 188, 191, 194, 196, 197, 198, 199, 204, 207, 208, 211]

theorem transferred : RawEntry witness split 65551 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65551 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65551 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65551) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65551+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65551) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65551 frame ∧
      Highway (fun i => orbit v (65551+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x616
