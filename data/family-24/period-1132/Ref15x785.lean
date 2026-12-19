import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x785 161 0xe00000000100000000100000000000000100200000000000000000000000000000100200000100200000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 4194
#last_grid gridRef15x785 runRef15x785

namespace Ref15x785
def rule := Lift.literal 160 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 150, 151, 152, 153, 155, 156, 158, 159]
def split : Second.Split 13 := ⟨6,3,12,4,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-1),.east⟩
def schedule := 0xe00000000100000000100000000000000100200000000000000000000000000000100200000100200000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 150, 151, 152, 153, 155, 156, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=160) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 150, 151, 152, 153, 155, 156, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 4194 (start 16) gridRef15x785 := runRef15x785

theorem grid : Lift.gate 161 33 16 frame split 46022
    (Carrier.stop 161 schedule gridRef15x785) = true := by decide +kernel

theorem entered : Lift.Entry rule 46022 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-22,37,39⟩ 160 16 46022
    (Carrier.stop 161 schedule gridRef15x785) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46022 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46022 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 150, 151, 152, 153, 155, 156, 158, 159]

theorem transferred : RawEntry witness split 46022 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46022 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46022 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46022) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46022+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46022) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46022 frame ∧
      Highway (fun i => orbit v (46022+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x785
