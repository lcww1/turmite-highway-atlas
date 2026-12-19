import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x053 149 0xd00e00f00000100200300000000100200300400500000100200000100200000000100000000000100000000000100200300000000000100000100200300000100000100200000100200000000000000000000000000000100200300000000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 3946
#last_grid gridRef14x053 runRef14x053

namespace Ref14x053
def rule := Lift.literal 148 [12, 26, 40, 54, 68, 82, 85, 86, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 105, 107, 111, 113, 114, 115, 119, 120, 121, 123, 124, 125, 127, 128, 131, 134, 140, 141, 145]
def split : Second.Split 12 := ⟨0,4,1,9,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,25),.north⟩
def schedule := 0xd00e00f00000100200300000000100200300400500000100200000100200000000100000000000100000000000100200300000000000100000100200300000100000100200000100200000000000000000000000000000100200300000000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[12, 26, 40, 54, 68, 82, 85, 86, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 105, 107, 111, 113, 114, 115, 119, 120, 121, 123, 124, 125, 127, 128, 131, 134, 140, 141, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=148) (rs:=[12, 26, 40, 54, 68, 82, 85, 86, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 105, 107, 111, 113, 114, 115, 119, 120, 121, 123, 124, 125, 127, 128, 131, 134, 140, 141, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 3946 (start 17) gridRef14x053 := runRef14x053

theorem grid : Lift.gate 149 13 17 frame split 44547
    (Carrier.stop 149 schedule gridRef14x053) = true := by decide +kernel

theorem entered : Lift.Entry rule 44547 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,37,43⟩ 148 17 44547
    (Carrier.stop 149 schedule gridRef14x053) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44547 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44547 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [12, 26, 40, 54, 68, 82, 85, 86, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 105, 107, 111, 113, 114, 115, 119, 120, 121, 123, 124, 125, 127, 128, 131, 134, 140, 141, 145]

theorem transferred : RawEntry witness split 44547 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44547 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44547 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44547) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44547+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44547) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44547 frame ∧
      Highway (fun i => orbit v (44547+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x053
