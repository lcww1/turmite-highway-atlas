import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x221 146 0xd00e00f01000000100200300400500000000100000000100000000000100000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1427
#last_grid gridRef14x221 runRef14x221

namespace Ref14x221
def rule := Lift.literal 145 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 141]
def split : Second.Split 12 := ⟨8,4,12,1,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01000000100200300400500000000100000000100000000000100000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=145) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 1427 (start 11) gridRef14x221 := runRef14x221

theorem grid : Lift.gate 146 13 11 frame split 17683
    (Carrier.stop 146 schedule gridRef14x221) = true := by decide +kernel

theorem entered : Lift.Entry rule 17683 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 145 11 17683
    (Carrier.stop 146 schedule gridRef14x221) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17683 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17683 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 141]

theorem transferred : RawEntry witness split 17683 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17683 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17683 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=17683) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17683+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=17683) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17683 frame ∧
      Highway (fun i => orbit v (17683+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x221
