import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x208 136 0xd00000100000000100000100200000100000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1313
#last_grid gridRef14x208 runRef14x208

namespace Ref14x208
def rule := Lift.literal 135 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 126, 129, 131, 132, 134]
def split : Second.Split 12 := ⟨8,5,12,1,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000000100000100200000100000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 126, 129, 131, 132, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=135) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 126, 129, 131, 132, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 1313 (start 11) gridRef14x208 := runRef14x208

theorem grid : Lift.gate 136 13 11 frame split 17091
    (Carrier.stop 136 schedule gridRef14x208) = true := by decide +kernel

theorem entered : Lift.Entry rule 17091 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 135 11 17091
    (Carrier.stop 136 schedule gridRef14x208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17091 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17091 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 126, 129, 131, 132, 134]

theorem transferred : RawEntry witness split 17091 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17091 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17091 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=17091) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17091+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=17091) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17091 frame ∧
      Highway (fun i => orbit v (17091+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x208
