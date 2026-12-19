import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x112 174 0xe00f01000000100000000100000000100200300000100200000100000100200300000000000000000100000100200000000000000100200300400000100000000000100200300000000100000100000100200000000100200300400500600000100000000100200300400500000100200300000100200000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 3545
#last_grid gridRef15x112 runRef15x112

namespace Ref15x112
def rule := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 139, 140, 141, 142, 145, 147, 148, 149, 150, 151, 155, 157, 160, 164, 165, 167, 168, 170]
def split : Second.Split 13 := ⟨10,3,13,0,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f01000000100000000100000000100200300000100200000100000100200300000000000000000100000100200000000000000100200300400000100000000000100200300000000100000100000100200000000100200300400500600000100000000100200300400500000100200300000100200000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 139, 140, 141, 142, 145, 147, 148, 149, 150, 151, 155, 157, 160, 164, 165, 167, 168, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 139, 140, 141, 142, 145, 147, 148, 149, 150, 151, 155, 157, 160, 164, 165, 167, 168, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 3545 (start 17) gridRef15x112 := runRef15x112

theorem grid : Lift.gate 174 15 17 frame split 34847
    (Carrier.stop 174 schedule gridRef15x112) = true := by decide +kernel

theorem entered : Lift.Entry rule 34847 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-14,28,32⟩ 173 17 34847
    (Carrier.stop 174 schedule gridRef15x112) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34847 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34847 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [13, 28, 43, 58, 73, 87, 88, 93, 94, 97, 101, 107, 108, 110, 117, 118, 121, 123, 125, 126, 130, 131, 132, 134, 139, 140, 141, 142, 145, 147, 148, 149, 150, 151, 155, 157, 160, 164, 165, 167, 168, 170]

theorem transferred : RawEntry witness split 34847 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34847 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34847 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=34847) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34847+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=34847) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34847 frame ∧
      Highway (fun i => orbit v (34847+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x112
