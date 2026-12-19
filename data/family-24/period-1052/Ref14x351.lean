import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x351 152 0xd00000000000100000000100000000100000100000100000100000000100200300400500600000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 4564
#last_grid gridRef14x351 runRef14x351

namespace Ref14x351
def rule := Lift.literal 151 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 133, 134, 136, 138, 140, 142, 143, 145, 146, 148, 149, 150]
def split : Second.Split 12 := ⟨7,5,12,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xd00000000000100000000100000000100000100000100000100000000100200300400500600000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 133, 134, 136, 138, 140, 142, 143, 145, 146, 148, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=151) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 133, 134, 136, 138, 140, 142, 143, 145, 146, 148, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4564 (start 26) gridRef14x351 := runRef14x351

theorem grid : Lift.gate 152 18 26 frame split 41321
    (Carrier.stop 152 schedule gridRef14x351) = true := by decide +kernel

theorem entered : Lift.Entry rule 41321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-12,34,41⟩ 151 26 41321
    (Carrier.stop 152 schedule gridRef14x351) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41321 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41321 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 133, 134, 136, 138, 140, 142, 143, 145, 146, 148, 149, 150]

theorem transferred : RawEntry witness split 41321 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41321 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41321 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=41321) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41321+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=41321) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41321 frame ∧
      Highway (fun i => orbit v (41321+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x351
