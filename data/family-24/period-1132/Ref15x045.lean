import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x045 176 0xe00000000000100200000100200300400000100000000000000100200300400500600700800900a00b00000100000100200000100200300400500600700800000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 3237
#last_grid gridRef15x045 runRef15x045

namespace Ref15x045
def rule := Lift.literal 175 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 145, 147, 159, 160, 161, 162, 164, 169, 172, 173, 174]
def split : Second.Split 13 := ⟨10,8,10,0,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00000000000100200000100200300400000100000000000000100200300400500600700800900a00b00000100000100200000100200300400500600700800000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 145, 147, 159, 160, 161, 162, 164, 169, 172, 173, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=175) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 145, 147, 159, 160, 161, 162, 164, 169, 172, 173, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 3237 (start 19) gridRef15x045 := runRef15x045

theorem grid : Lift.gate 176 13 19 frame split 32659
    (Carrier.stop 176 schedule gridRef15x045) = true := by decide +kernel

theorem entered : Lift.Entry rule 32659 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,32,26⟩ 175 19 32659
    (Carrier.stop 176 schedule gridRef15x045) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32659 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32659 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 142, 145, 147, 159, 160, 161, 162, 164, 169, 172, 173, 174]

theorem transferred : RawEntry witness split 32659 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32659 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32659 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32659) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32659+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32659) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32659 frame ∧
      Highway (fun i => orbit v (32659+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x045
