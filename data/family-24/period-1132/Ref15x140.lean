import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x140 168 0xe00f00000100000100200300400000100000100000000100000000000100000000000100200000100000100000100000000000000100000000000000000000000100200000000100200300000000000000100200300400500600700800900a00b00000100200000100200300000000000000000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 1971
#last_grid gridRef15x140 runRef15x140

namespace Ref15x140
def rule := Lift.literal 167 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 138, 140, 142, 145, 146, 147, 149, 150, 151, 153, 154, 156, 158, 163, 165]
def split : Second.Split 13 := ⟨0,10,0,10,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000100000100200300400000100000100000000100000000000100000000000100200000100000100000100000000000000100000000000000000000000100200000000100200300000000000000100200300400500600700800900a00b00000100200000100200300000000000000000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 138, 140, 142, 145, 146, 147, 149, 150, 151, 153, 154, 156, 158, 163, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 138, 140, 142, 145, 146, 147, 149, 150, 151, 153, 154, 156, 158, 163, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 1971 (start 11) gridRef15x140 := runRef15x140

theorem grid : Lift.gate 168 13 11 frame split 22967
    (Carrier.stop 168 schedule gridRef15x140) = true := by decide +kernel

theorem entered : Lift.Entry rule 22967 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,27,29⟩ 167 11 22967
    (Carrier.stop 168 schedule gridRef15x140) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22967 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22967 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 138, 140, 142, 145, 146, 147, 149, 150, 151, 153, 154, 156, 158, 163, 165]

theorem transferred : RawEntry witness split 22967 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22967 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22967 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=22967) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22967+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=22967) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22967 frame ∧
      Highway (fun i => orbit v (22967+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x140
