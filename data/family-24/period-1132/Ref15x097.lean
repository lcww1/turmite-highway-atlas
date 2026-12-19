import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x097 197 0xe00000000100200000000000100000100000000100200000100200000000100000100200300400000100000100000000100200000000100000100200300400000000000100200300000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 5585
#last_grid gridRef15x097 runRef15x097

namespace Ref15x097
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 187, 189, 190, 191, 194, 195]
def split : Second.Split 13 := ⟨0,6,13,10,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xe00000000100200000000000100000100000000100200000100200000000100000100200300400000100000100000000100200000000100000100200300400000000000100200300000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 187, 189, 190, 191, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 187, 189, 190, 191, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 5585 (start 12) gridRef15x097 := runRef15x097

theorem grid : Lift.gate 197 19 12 frame split 51055
    (Carrier.stop 197 schedule gridRef15x097) = true := by decide +kernel

theorem entered : Lift.Entry rule 51055 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-26,31,41⟩ 196 12 51055
    (Carrier.stop 197 schedule gridRef15x097) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51055 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51055 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 187, 189, 190, 191, 194, 195]

theorem transferred : RawEntry witness split 51055 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51055 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51055 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51055) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51055+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51055) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51055 frame ∧
      Highway (fun i => orbit v (51055+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x097
