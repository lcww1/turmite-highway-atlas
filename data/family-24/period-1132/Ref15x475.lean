import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x475 177 0xe00000000100200000100200000000000100200000100000100200000000000000100000000100000100000100000000000000100200300400500600000000000000100200000100000000100200300000100200300400000000000000000100200300400000000100000000000000000000100200000100000000100000100000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 6054
#last_grid gridRef15x475 runRef15x475

namespace Ref15x475
def rule := Lift.literal 176 [13, 28, 43, 58, 73, 89, 90, 91, 93, 95, 96, 98, 101, 102, 103, 104, 105, 106, 108, 109, 114, 115, 116, 117, 118, 123, 127, 128, 130, 133, 134, 135, 136, 143, 144, 145, 146, 148, 150, 152, 153, 155, 156, 157, 158, 161, 163, 166, 167, 168, 171, 174, 175]
def split : Second.Split 13 := ⟨2,9,13,8,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-4),.south⟩
def schedule := 0xe00000000100200000100200000000000100200000100000100200000000000000100000000100000100000100000000000000100200300400500600000000000000100200000100000000100200300000100200300400000000000000000100200300400000000100000000000000000000100200000100000000100000100000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[13, 28, 43, 58, 73, 89, 90, 91, 93, 95, 96, 98, 101, 102, 103, 104, 105, 106, 108, 109, 114, 115, 116, 117, 118, 123, 127, 128, 130, 133, 134, 135, 136, 143, 144, 145, 146, 148, 150, 152, 153, 155, 156, 157, 158, 161, 163, 166, 167, 168, 171, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=176) (rs:=[13, 28, 43, 58, 73, 89, 90, 91, 93, 95, 96, 98, 101, 102, 103, 104, 105, 106, 108, 109, 114, 115, 116, 117, 118, 123, 127, 128, 130, 133, 134, 135, 136, 143, 144, 145, 146, 148, 150, 152, 153, 155, 156, 157, 158, 161, 163, 166, 167, 168, 171, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 6054 (start 25) gridRef15x475 := runRef15x475

theorem grid : Lift.gate 177 23 25 frame split 54029
    (Carrier.stop 177 schedule gridRef15x475) = true := by decide +kernel

theorem entered : Lift.Entry rule 54029 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,40,37⟩ 176 25 54029
    (Carrier.stop 177 schedule gridRef15x475) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54029 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54029 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [13, 28, 43, 58, 73, 89, 90, 91, 93, 95, 96, 98, 101, 102, 103, 104, 105, 106, 108, 109, 114, 115, 116, 117, 118, 123, 127, 128, 130, 133, 134, 135, 136, 143, 144, 145, 146, 148, 150, 152, 153, 155, 156, 157, 158, 161, 163, 166, 167, 168, 171, 174, 175]

theorem transferred : RawEntry witness split 54029 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54029 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54029 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54029) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54029+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54029) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54029 frame ∧
      Highway (fun i => orbit v (54029+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x475
