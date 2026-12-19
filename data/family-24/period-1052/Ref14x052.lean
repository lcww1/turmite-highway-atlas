import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x052 144 0xd00e00f00000100000100200000100200000000100000000100000000000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 2230
#last_grid gridRef14x052 runRef14x052

namespace Ref14x052
def rule := Lift.literal 143 [12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 125, 126, 128, 129, 131, 132, 135, 138, 140]
def split : Second.Split 12 := ⟨0,4,0,9,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,16),.west⟩
def schedule := 0xd00e00f00000100000100200000100200000000100000000100000000000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 125, 126, 128, 129, 131, 132, 135, 138, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=143) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 125, 126, 128, 129, 131, 132, 135, 138, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 2230 (start 20) gridRef14x052 := runRef14x052

theorem grid : Lift.gate 144 15 20 frame split 25204
    (Carrier.stop 144 schedule gridRef14x052) = true := by decide +kernel

theorem entered : Lift.Entry rule 25204 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-11,28,31⟩ 143 20 25204
    (Carrier.stop 144 schedule gridRef14x052) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25204 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25204 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 125, 126, 128, 129, 131, 132, 135, 138, 140]

theorem transferred : RawEntry witness split 25204 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25204 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25204 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25204) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25204+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25204) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25204 frame ∧
      Highway (fun i => orbit v (25204+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x052
