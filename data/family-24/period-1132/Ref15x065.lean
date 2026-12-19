import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x065 177 0xe00000100000100200000100000100000000100200000000000000100200300000100200300000000000100000000000000000000100000000100000000000000000000000100000000100200000100200300000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 5566
#last_grid gridRef15x065 runRef15x065

namespace Ref15x065
def rule := Lift.literal 176 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 125, 128, 129, 131, 132, 133, 134, 135, 136, 137, 139, 140, 142, 143, 144, 145, 146, 147, 149, 150, 151, 155, 159, 160, 161, 162, 165, 166, 168, 170, 173, 175]
def split : Second.Split 13 := ⟨0,4,9,10,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00000100000100200000100000100000000100200000000000000100200300000100200300000000000100000000000000000000100000000100000000000000000000000100000000100200000100200300000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 125, 128, 129, 131, 132, 133, 134, 135, 136, 137, 139, 140, 142, 143, 144, 145, 146, 147, 149, 150, 151, 155, 159, 160, 161, 162, 165, 166, 168, 170, 173, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=176) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 125, 128, 129, 131, 132, 133, 134, 135, 136, 137, 139, 140, 142, 143, 144, 145, 146, 147, 149, 150, 151, 155, 159, 160, 161, 162, 165, 166, 168, 170, 173, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 5566 (start 14) gridRef15x065 := runRef15x065

theorem grid : Lift.gate 177 20 14 frame split 45501
    (Carrier.stop 177 schedule gridRef15x065) = true := by decide +kernel

theorem entered : Lift.Entry rule 45501 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-24,33,39⟩ 176 14 45501
    (Carrier.stop 177 schedule gridRef15x065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45501 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45501 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 125, 128, 129, 131, 132, 133, 134, 135, 136, 137, 139, 140, 142, 143, 144, 145, 146, 147, 149, 150, 151, 155, 159, 160, 161, 162, 165, 166, 168, 170, 173, 175]

theorem transferred : RawEntry witness split 45501 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45501 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45501 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45501) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45501+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45501) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45501 frame ∧
      Highway (fun i => orbit v (45501+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x065
