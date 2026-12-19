import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x144 166 0xe00f01000000000000000000000100000100000100200300000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 6680
#last_grid gridRef15x144 runRef15x144

namespace Ref15x144
def rule := Lift.literal 165 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 161, 162]
def split : Second.Split 13 := ⟨10,1,9,0,10,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-23),.east⟩
def schedule := 0xe00f01000000000000000000000100000100000100200300000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=165) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 6680 (start 17) gridRef15x144 := runRef15x144

theorem grid : Lift.gate 166 15 17 frame split 64902
    (Carrier.stop 166 schedule gridRef15x144) = true := by decide +kernel

theorem entered : Lift.Entry rule 64902 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-26,40,41⟩ 165 17 64902
    (Carrier.stop 166 schedule gridRef15x144) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64902 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64902 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 161, 162]

theorem transferred : RawEntry witness split 64902 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64902 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64902 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64902) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64902+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64902) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64902 frame ∧
      Highway (fun i => orbit v (64902+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x144
