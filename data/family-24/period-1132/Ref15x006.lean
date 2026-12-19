import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x006 168 0xe00f00000100000100200000100200000000000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 3935
#last_grid gridRef15x006 runRef15x006

namespace Ref15x006
def rule := Lift.literal 167 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 156, 157, 160, 163, 165]
def split : Second.Split 13 := ⟨10,11,7,0,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f00000100000100200000100200000000000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 156, 157, 160, 163, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 156, 157, 160, 163, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 3935 (start 20) gridRef15x006 := runRef15x006

theorem grid : Lift.gate 168 13 20 frame split 35667
    (Carrier.stop 168 schedule gridRef15x006) = true := by decide +kernel

theorem entered : Lift.Entry rule 35667 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,33,29⟩ 167 20 35667
    (Carrier.stop 168 schedule gridRef15x006) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35667 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35667 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 156, 157, 160, 163, 165]

theorem transferred : RawEntry witness split 35667 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35667 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35667 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35667) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35667+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35667) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35667 frame ∧
      Highway (fun i => orbit v (35667+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x006
