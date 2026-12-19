import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x556 214 0xd00000000100000100000100200300000100200300000100000000100200000000100200000000100200000100000000100000100200000000000100200300000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 29 "" 16384 20284
#last_grid gridRef14x556 runRef14x556

namespace Ref14x556
def rule := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 175, 176, 177, 180, 182, 183, 185, 188, 189, 192, 193, 196, 197, 199, 203, 207, 209, 211, 212]
def split : Second.Split 12 := ⟨6,1,2,3,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-8),.south⟩
def schedule := 0xd00000000100000100000100200300000100200300000100000000100200000000100200000000100200000100000000100000100200000000000100200300000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 175, 176, 177, 180, 182, 183, 185, 188, 189, 192, 193, 196, 197, 199, 203, 207, 209, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 175, 176, 177, 180, 182, 183, 185, 188, 189, 192, 193, 196, 197, 199, 203, 207, 209, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 20284 (start 29) gridRef14x556 := runRef14x556

theorem grid : Lift.gate 214 24 29 frame split 120821
    (Carrier.stop 214 schedule gridRef14x556) = true := by decide +kernel

theorem entered : Lift.Entry rule 120821 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-20,47,56⟩ 213 29 120821
    (Carrier.stop 214 schedule gridRef14x556) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 120821 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 120821 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 175, 176, 177, 180, 182, 183, 185, 188, 189, 192, 193, 196, 197, 199, 203, 207, 209, 211, 212]

theorem transferred : RawEntry witness split 120821 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 120821 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 120821 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=120821) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (120821+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=120821) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 120821 frame ∧
      Highway (fun i => orbit v (120821+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x556
