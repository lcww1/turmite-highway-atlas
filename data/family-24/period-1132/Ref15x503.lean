import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x503 174 0xe00f00000000000100000000100000000100000000000100200000100000100000000100200300400500600700800000000000100200000000000000100200300000000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2211
#last_grid gridRef15x503 runRef15x503

namespace Ref15x503
def rule := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 130, 134, 135, 136, 137, 140, 141, 142, 151, 152, 154, 156, 159, 160, 161, 163, 164, 166, 167, 169, 170, 171]
def split : Second.Split 13 := ⟨2,11,13,8,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000000100000000100000000100000000000100200000100000100000000100200300400500600700800000000000100200000000000000100200300000000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 130, 134, 135, 136, 137, 140, 141, 142, 151, 152, 154, 156, 159, 160, 161, 163, 164, 166, 167, 169, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 130, 134, 135, 136, 137, 140, 141, 142, 151, 152, 154, 156, 159, 160, 161, 163, 164, 166, 167, 169, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 2211 (start 11) gridRef15x503 := runRef15x503

theorem grid : Lift.gate 174 13 11 frame split 28103
    (Carrier.stop 174 schedule gridRef15x503) = true := by decide +kernel

theorem entered : Lift.Entry rule 28103 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,28,30⟩ 173 11 28103
    (Carrier.stop 174 schedule gridRef15x503) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28103 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28103 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 130, 134, 135, 136, 137, 140, 141, 142, 151, 152, 154, 156, 159, 160, 161, 163, 164, 166, 167, 169, 170, 171]

theorem transferred : RawEntry witness split 28103 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28103 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28103 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=28103) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28103+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=28103) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28103 frame ∧
      Highway (fun i => orbit v (28103+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x503
