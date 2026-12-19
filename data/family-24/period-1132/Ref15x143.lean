import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x143 171 0xe00f00000000000100000000000000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 3645
#last_grid gridRef15x143 runRef15x143

namespace Ref15x143
def rule := Lift.literal 170 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 162, 163, 164, 166, 167, 168]
def split : Second.Split 13 := ⟨10,1,10,0,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f00000000000100000000000000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 162, 163, 164, 166, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=170) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 162, 163, 164, 166, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 3645 (start 19) gridRef15x143 := runRef15x143

theorem grid : Lift.gate 171 13 19 frame split 34779
    (Carrier.stop 171 schedule gridRef15x143) = true := by decide +kernel

theorem entered : Lift.Entry rule 34779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,32,29⟩ 170 19 34779
    (Carrier.stop 171 schedule gridRef15x143) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34779 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 162, 163, 164, 166, 167, 168]

theorem transferred : RawEntry witness split 34779 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34779 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=34779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34779+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=34779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34779 frame ∧
      Highway (fun i => orbit v (34779+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x143
