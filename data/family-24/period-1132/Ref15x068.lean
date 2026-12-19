import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x068 163 0xe00000100000000100200300400000000100000000000000000100200000000000100200300000000100200000100200000000100000100000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 4431
#last_grid gridRef15x068 runRef15x068

namespace Ref15x068
def rule := Lift.literal 162 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 141, 142, 143, 146, 147, 148, 149, 150, 152, 153, 158, 159, 161]
def split : Second.Split 13 := ⟨10,7,1,0,4,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xe00000100000000100200300400000000100000000000000000100200000000000100200300000000100200000100200000000100000100000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 141, 142, 143, 146, 147, 148, 149, 150, 152, 153, 158, 159, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=162) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 141, 142, 143, 146, 147, 148, 149, 150, 152, 153, 158, 159, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 4431 (start 21) gridRef15x068 := runRef15x068

theorem grid : Lift.gate 163 19 21 frame split 48695
    (Carrier.stop 163 schedule gridRef15x068) = true := by decide +kernel

theorem entered : Lift.Entry rule 48695 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,37,41⟩ 162 21 48695
    (Carrier.stop 163 schedule gridRef15x068) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48695 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48695 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 141, 142, 143, 146, 147, 148, 149, 150, 152, 153, 158, 159, 161]

theorem transferred : RawEntry witness split 48695 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48695 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48695 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48695) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48695+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48695) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48695 frame ∧
      Highway (fun i => orbit v (48695+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x068
