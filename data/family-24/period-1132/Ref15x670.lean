import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x670 179 0xe00000100000100000100200300000100000100000100000100000100000100000100000100000100200000100000100200300000100000100200300400000100000100200000100000000100200300400500000100200000100200300400500600700000000100000000100200300400500000000100200000100200300400500600700800000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 3317
#last_grid gridRef15x670 runRef15x670

namespace Ref15x670
def rule := Lift.literal 178 [13, 28, 43, 58, 73, 89, 98, 101, 102, 108, 109, 111, 112, 120, 123, 129, 130, 132, 135, 137, 142, 144, 148, 150, 153, 155, 157, 159, 161, 163, 165, 167, 169, 173, 175, 177]
def split : Second.Split 13 := ⟨3,11,12,7,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,-31),.south⟩
def schedule := 0xe00000100000100000100200300000100000100000100000100000100000100000100000100000100200000100000100200300000100000100200300400000100000100200000100000000100200300400500000100200000100200300400500600700000000100000000100200300400500000000100200000100200300400500600700800000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[13, 28, 43, 58, 73, 89, 98, 101, 102, 108, 109, 111, 112, 120, 123, 129, 130, 132, 135, 137, 142, 144, 148, 150, 153, 155, 157, 159, 161, 163, 165, 167, 169, 173, 175, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=178) (rs:=[13, 28, 43, 58, 73, 89, 98, 101, 102, 108, 109, 111, 112, 120, 123, 129, 130, 132, 135, 137, 142, 144, 148, 150, 153, 155, 157, 159, 161, 163, 165, 167, 169, 173, 175, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 3317 (start 17) gridRef15x670 := runRef15x670

theorem grid : Lift.gate 179 13 17 frame split 48979
    (Carrier.stop 179 schedule gridRef15x670) = true := by decide +kernel

theorem entered : Lift.Entry rule 48979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-32,36,48⟩ 178 17 48979
    (Carrier.stop 179 schedule gridRef15x670) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48979 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48979 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [13, 28, 43, 58, 73, 89, 98, 101, 102, 108, 109, 111, 112, 120, 123, 129, 130, 132, 135, 137, 142, 144, 148, 150, 153, 155, 157, 159, 161, 163, 165, 167, 169, 173, 175, 177]

theorem transferred : RawEntry witness split 48979 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48979 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48979 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48979) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48979+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48979) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48979 frame ∧
      Highway (fun i => orbit v (48979+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x670
