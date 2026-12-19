import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x402 134 0xd00e00f01001101200000000100200000100200000000000000000000100200000000000100200000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 2549
#last_grid gridRef14x402 runRef14x402

namespace Ref14x402
def rule := Lift.literal 133 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 110, 111, 112, 115, 116, 117, 118, 119, 120, 123, 126, 127]
def split : Second.Split 12 := ⟨7,2,0,2,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00e00f01001101200000000100200000100200000000000000000000100200000000000100200000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 110, 111, 112, 115, 116, 117, 118, 119, 120, 123, 126, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=133) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 110, 111, 112, 115, 116, 117, 118, 119, 120, 123, 126, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 2549 (start 20) gridRef14x402 := runRef14x402

theorem grid : Lift.gate 134 13 20 frame split 25827
    (Carrier.stop 134 schedule gridRef14x402) = true := by decide +kernel

theorem entered : Lift.Entry rule 25827 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,29,27⟩ 133 20 25827
    (Carrier.stop 134 schedule gridRef14x402) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25827 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25827 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 110, 111, 112, 115, 116, 117, 118, 119, 120, 123, 126, 127]

theorem transferred : RawEntry witness split 25827 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25827 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25827 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25827) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25827+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25827) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25827 frame ∧
      Highway (fun i => orbit v (25827+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x402
