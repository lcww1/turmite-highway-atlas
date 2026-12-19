import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x773 209 0xe00000000000000100200300000000100200300400500600700800900000100200000000100200000000000000000100000000000000000000000000100000100000100200300000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 5531
#last_grid gridRef15x773 runRef15x773

namespace Ref15x773
def rule := Lift.literal 208 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 165, 167, 169, 170, 171, 172, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 186, 189, 199, 200, 204, 205, 206, 207]
def split : Second.Split 13 := ⟨6,4,10,4,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000000100200300000000100200300400500600700800900000100200000000100200000000000000000100000000000000000000000000100000100000100200300000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 165, 167, 169, 170, 171, 172, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 186, 189, 199, 200, 204, 205, 206, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=208) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 165, 167, 169, 170, 171, 172, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 186, 189, 199, 200, 204, 205, 206, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 5531 (start 20) gridRef15x773 := runRef15x773

theorem grid : Lift.gate 209 13 20 frame split 43931
    (Carrier.stop 209 schedule gridRef15x773) = true := by decide +kernel

theorem entered : Lift.Entry rule 43931 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,33,31⟩ 208 20 43931
    (Carrier.stop 209 schedule gridRef15x773) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43931 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43931 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 165, 167, 169, 170, 171, 172, 173, 174, 175, 176, 178, 179, 180, 181, 182, 185, 186, 189, 199, 200, 204, 205, 206, 207]

theorem transferred : RawEntry witness split 43931 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43931 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43931 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=43931) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43931+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=43931) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43931 frame ∧
      Highway (fun i => orbit v (43931+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x773
