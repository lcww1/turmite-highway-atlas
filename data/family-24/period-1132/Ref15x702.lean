import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x702 151 0xe00f01000000100200000100000100200000100000000000000000000100200000000000000100200300000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 2507
#last_grid gridRef15x702 runRef15x702

namespace Ref15x702
def rule := Lift.literal 150 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 126, 127, 128, 129, 132, 133, 134, 135, 136, 137, 139, 142, 144, 147]
def split : Second.Split 13 := ⟨4,2,2,6,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f01000000100200000100000100200000100000000000000000000100200000000000000100200300000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 126, 127, 128, 129, 132, 133, 134, 135, 136, 137, 139, 142, 144, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=150) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 126, 127, 128, 129, 132, 133, 134, 135, 136, 137, 139, 142, 144, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2507 (start 14) gridRef15x702 := runRef15x702

theorem grid : Lift.gate 151 13 14 frame split 24151
    (Carrier.stop 151 schedule gridRef15x702) = true := by decide +kernel

theorem entered : Lift.Entry rule 24151 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,24,25⟩ 150 14 24151
    (Carrier.stop 151 schedule gridRef15x702) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24151 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24151 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 126, 127, 128, 129, 132, 133, 134, 135, 136, 137, 139, 142, 144, 147]

theorem transferred : RawEntry witness split 24151 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24151 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24151 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=24151) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24151+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=24151) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24151 frame ∧
      Highway (fun i => orbit v (24151+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x702
