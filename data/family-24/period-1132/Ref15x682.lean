import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x682 200 0xe00000000100200300000100200300400000000000000100200300400500600700800900000100000000000000100200000100200000000000000100200300000000000000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 5717
#last_grid gridRef15x682 runRef15x682

namespace Ref15x682
def rule := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 155, 156, 157, 161, 162, 163, 164, 167, 170, 171, 172, 173, 175, 185, 186, 187, 188, 193, 197, 198]
def split : Second.Split 13 := ⟨4,0,10,6,11,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100200300000100200300400000000000000100200300400500600700800900000100000000000000100200000100200000000000000100200300000000000000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 155, 156, 157, 161, 162, 163, 164, 167, 170, 171, 172, 173, 175, 185, 186, 187, 188, 193, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=199) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 155, 156, 157, 161, 162, 163, 164, 167, 170, 171, 172, 173, 175, 185, 186, 187, 188, 193, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5717 (start 19) gridRef15x682 := runRef15x682

theorem grid : Lift.gate 200 13 19 frame split 46143
    (Carrier.stop 200 schedule gridRef15x682) = true := by decide +kernel

theorem entered : Lift.Entry rule 46143 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-14,32,32⟩ 199 19 46143
    (Carrier.stop 200 schedule gridRef15x682) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46143 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46143 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 155, 156, 157, 161, 162, 163, 164, 167, 170, 171, 172, 173, 175, 185, 186, 187, 188, 193, 197, 198]

theorem transferred : RawEntry witness split 46143 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46143 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46143 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46143) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46143+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46143) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46143 frame ∧
      Highway (fun i => orbit v (46143+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x682
