import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x462 197 0xe00000100200300000000100200300000100200300400500600700800900a00b00000000100200300400500600700800000100000100000000000100200300400500600000100200000000000000000000000100000100000100000100000000100000000000100000100200000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 4989
#last_grid gridRef15x462 runRef15x462

namespace Ref15x462
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 158, 159, 160, 162, 164, 173, 174, 186, 190, 191, 195]
def split : Second.Split 13 := ⟨8,2,13,2,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200300000000100200300000100200300400500600700800900a00b00000000100200300400500600700800000100000100000000000100200300400500600000100200000000000000000000000100000100000100000100000000100000000000100000100200000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 158, 159, 160, 162, 164, 173, 174, 186, 190, 191, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 158, 159, 160, 162, 164, 173, 174, 186, 190, 191, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 4989 (start 17) gridRef15x462 := runRef15x462

theorem grid : Lift.gate 197 16 17 frame split 53743
    (Carrier.stop 197 schedule gridRef15x462) = true := by decide +kernel

theorem entered : Lift.Entry rule 53743 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,40,39⟩ 196 17 53743
    (Carrier.stop 197 schedule gridRef15x462) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53743 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53743 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 158, 159, 160, 162, 164, 173, 174, 186, 190, 191, 195]

theorem transferred : RawEntry witness split 53743 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53743 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53743 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53743) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53743+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53743) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53743 frame ∧
      Highway (fun i => orbit v (53743+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x462
