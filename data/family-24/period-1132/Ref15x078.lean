import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x078 191 0xe00000000000100000100000000000000100200300400000000100000100200300000100200000100200300000100200000100200300000100200000000000100200300000000100000100200300400500600700800000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 7797
#last_grid gridRef15x078 runRef15x078

namespace Ref15x078
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 149, 150, 151, 154, 158, 161, 165, 168, 172, 174, 175, 180, 181, 182, 183, 185, 187, 188, 189]
def split : Second.Split 13 := ⟨0,5,8,10,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000100000100000000000000100200300400000000100000100200300000100200000100200300000100200000100200300000100200000000000100200300000000100000100200300400500600700800000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 149, 150, 151, 154, 158, 161, 165, 168, 172, 174, 175, 180, 181, 182, 183, 185, 187, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 149, 150, 151, 154, 158, 161, 165, 168, 172, 174, 175, 180, 181, 182, 183, 185, 187, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 7797 (start 24) gridRef15x078 := runRef15x078

theorem grid : Lift.gate 191 13 24 frame split 62643
    (Carrier.stop 191 schedule gridRef15x078) = true := by decide +kernel

theorem entered : Lift.Entry rule 62643 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,40,36⟩ 190 24 62643
    (Carrier.stop 191 schedule gridRef15x078) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62643 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62643 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 144, 145, 149, 150, 151, 154, 158, 161, 165, 168, 172, 174, 175, 180, 181, 182, 183, 185, 187, 188, 189]

theorem transferred : RawEntry witness split 62643 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62643 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62643 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62643) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62643+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62643) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62643 frame ∧
      Highway (fun i => orbit v (62643+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x078
