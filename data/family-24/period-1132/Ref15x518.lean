import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x518 177 0xe00000000100200300400500600700000000100000100000000000000000000100000100000100200000100200300000000000100000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 3807
#last_grid gridRef15x518 runRef15x518

namespace Ref15x518
def rule := Lift.literal 176 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 143, 144, 145, 149, 152, 154, 156, 157, 158, 159, 160, 161, 163, 165, 166, 174, 175]
def split : Second.Split 13 := ⟨7,10,13,3,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000100200300400500600700000000100000100000000000000000000100000100000100200000100200300000000000100000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 143, 144, 145, 149, 152, 154, 156, 157, 158, 159, 160, 161, 163, 165, 166, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=176) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 143, 144, 145, 149, 152, 154, 156, 157, 158, 159, 160, 161, 163, 165, 166, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 3807 (start 17) gridRef15x518 := runRef15x518

theorem grid : Lift.gate 177 13 17 frame split 39203
    (Carrier.stop 177 schedule gridRef15x518) = true := by decide +kernel

theorem entered : Lift.Entry rule 39203 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,34,31⟩ 176 17 39203
    (Carrier.stop 177 schedule gridRef15x518) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39203 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39203 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 143, 144, 145, 149, 152, 154, 156, 157, 158, 159, 160, 161, 163, 165, 166, 174, 175]

theorem transferred : RawEntry witness split 39203 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39203 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39203 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39203) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39203+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39203) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39203 frame ∧
      Highway (fun i => orbit v (39203+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x518
