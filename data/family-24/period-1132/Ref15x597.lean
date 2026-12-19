import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x597 150 0xe00000000100200000000100000100000000000000100000100200000000000100000100200000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 2618
#last_grid gridRef15x597 runRef15x597

namespace Ref15x597
def rule := Lift.literal 149 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 129, 130, 131, 134, 136, 137, 138, 139, 141, 143, 144, 147, 148]
def split : Second.Split 13 := ⟨3,6,9,7,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00000000100200000000100000100000000000000100000100200000000000100000100200000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 129, 130, 131, 134, 136, 137, 138, 139, 141, 143, 144, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=149) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 129, 130, 131, 134, 136, 137, 138, 139, 141, 143, 144, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 2618 (start 14) gridRef15x597 := runRef15x597

theorem grid : Lift.gate 150 13 14 frame split 24585
    (Carrier.stop 150 schedule gridRef15x597) = true := by decide +kernel

theorem entered : Lift.Entry rule 24585 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,26,28⟩ 149 14 24585
    (Carrier.stop 150 schedule gridRef15x597) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24585 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24585 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 129, 130, 131, 134, 136, 137, 138, 139, 141, 143, 144, 147, 148]

theorem transferred : RawEntry witness split 24585 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24585 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24585 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=24585) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24585+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=24585) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24585 frame ∧
      Highway (fun i => orbit v (24585+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x597
