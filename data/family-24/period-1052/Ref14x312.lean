import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x312 150 0xd00000100000100000000100000000100000100000000100000000000100200300000000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 2727
#last_grid gridRef14x312 runRef14x312

namespace Ref14x312
def rule := Lift.literal 149 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 140, 141, 143, 144, 146, 148]
def split : Second.Split 12 := ⟨2,2,0,7,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xd00000100000100000000100000000100000100000000100000000000100200300000000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 140, 141, 143, 144, 146, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=149) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 140, 141, 143, 144, 146, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 2727 (start 21) gridRef14x312 := runRef14x312

theorem grid : Lift.gate 150 20 21 frame split 23659
    (Carrier.stop 150 schedule gridRef14x312) = true := by decide +kernel

theorem entered : Lift.Entry rule 23659 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,29,26⟩ 149 21 23659
    (Carrier.stop 150 schedule gridRef14x312) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23659 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23659 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 140, 141, 143, 144, 146, 148]

theorem transferred : RawEntry witness split 23659 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23659 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23659 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23659) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23659+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23659) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23659 frame ∧
      Highway (fun i => orbit v (23659+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x312
