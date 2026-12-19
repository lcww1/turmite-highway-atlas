import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x286 193 0xe00000000000100000100000100000000000100000100000100200000100000000100200000000000100200000100200000100000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 5735
#last_grid gridRef15x286 runRef15x286

namespace Ref15x286
def rule := Lift.literal 192 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 166, 167, 168, 171, 172, 174, 177, 179, 181, 182, 183, 185, 187, 189, 190, 191]
def split : Second.Split 13 := ⟨9,3,7,1,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000100000100000100000000000100000100000100200000100000000100200000000000100200000100200000100000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 166, 167, 168, 171, 172, 174, 177, 179, 181, 182, 183, 185, 187, 189, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=192) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 166, 167, 168, 171, 172, 174, 177, 179, 181, 182, 183, 185, 187, 189, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 5735 (start 21) gridRef15x286 := runRef15x286

theorem grid : Lift.gate 193 13 21 frame split 44611
    (Carrier.stop 193 schedule gridRef15x286) = true := by decide +kernel

theorem entered : Lift.Entry rule 44611 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,34,31⟩ 192 21 44611
    (Carrier.stop 193 schedule gridRef15x286) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44611 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44611 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 166, 167, 168, 171, 172, 174, 177, 179, 181, 182, 183, 185, 187, 189, 190, 191]

theorem transferred : RawEntry witness split 44611 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44611 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44611 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44611) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44611+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44611) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44611 frame ∧
      Highway (fun i => orbit v (44611+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x286
