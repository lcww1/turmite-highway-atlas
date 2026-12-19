import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x063 141 0xd00e00f01001101200000100200000100000100000100000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1645
#last_grid gridRef14x063 runRef14x063

namespace Ref14x063
def rule := Lift.literal 140 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 127, 129, 131, 134]
def split : Second.Split 12 := ⟨0,4,11,9,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0xd00e00f01001101200000100200000100000100000100000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 127, 129, 131, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=140) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 127, 129, 131, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 1645 (start 11) gridRef14x063 := runRef14x063

theorem grid : Lift.gate 141 15 11 frame split 21284
    (Carrier.stop 141 schedule gridRef14x063) = true := by decide +kernel

theorem entered : Lift.Entry rule 21284 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-23,28,29⟩ 140 11 21284
    (Carrier.stop 141 schedule gridRef14x063) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21284 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21284 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 127, 129, 131, 134]

theorem transferred : RawEntry witness split 21284 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21284 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21284 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21284) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21284+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21284) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21284 frame ∧
      Highway (fun i => orbit v (21284+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x063
