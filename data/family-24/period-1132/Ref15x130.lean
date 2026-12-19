import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x130 160 0xe00000100200000100000000100000000000100200300400500600700000000100000000000100000000100200300400000100000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 3361
#last_grid gridRef15x130 runRef15x130

namespace Ref15x130
def rule := Lift.literal 159 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 132, 133, 135, 136, 137, 139, 140, 148, 149, 150, 152, 153, 155, 158]
def split : Second.Split 13 := ⟨0,9,4,10,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000100200000100000000100000000000100200300400500600700000000100000000000100000000100200300400000100000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 132, 133, 135, 136, 137, 139, 140, 148, 149, 150, 152, 153, 155, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=159) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 132, 133, 135, 136, 137, 139, 140, 148, 149, 150, 152, 153, 155, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 3361 (start 13) gridRef15x130 := runRef15x130

theorem grid : Lift.gate 160 13 13 frame split 30419
    (Carrier.stop 160 schedule gridRef15x130) = true := by decide +kernel

theorem entered : Lift.Entry rule 30419 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,26,31⟩ 159 13 30419
    (Carrier.stop 160 schedule gridRef15x130) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30419 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30419 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 132, 133, 135, 136, 137, 139, 140, 148, 149, 150, 152, 153, 155, 158]

theorem transferred : RawEntry witness split 30419 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30419 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30419 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30419) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30419+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30419) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30419 frame ∧
      Highway (fun i => orbit v (30419+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x130
