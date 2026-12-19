import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x741 154 0xe00000100200300400500000000000100000100000100000100000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4801
#last_grid gridRef15x741 runRef15x741

namespace Ref15x741
def rule := Lift.literal 153 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 152]
def split : Second.Split 13 := ⟨4,4,13,6,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200300400500000000000100000100000100000100000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=153) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 4801 (start 13) gridRef15x741 := runRef15x741

theorem grid : Lift.gate 154 13 13 frame split 54739
    (Carrier.stop 154 schedule gridRef15x741) = true := by decide +kernel

theorem entered : Lift.Entry rule 54739 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,31,47⟩ 153 13 54739
    (Carrier.stop 154 schedule gridRef15x741) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54739 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54739 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 152]

theorem transferred : RawEntry witness split 54739 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54739 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54739 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54739) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54739+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54739) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54739 frame ∧
      Highway (fun i => orbit v (54739+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x741
