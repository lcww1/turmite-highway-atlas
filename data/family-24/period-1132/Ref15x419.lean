import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x419 189 0xe00f00000000100000000100200000000100200300400000000000000000100000100000100200300400500000000000000100200000100000100200300000100200000000000000100000000000000000000000100200300000000100000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4447
#last_grid gridRef15x419 runRef15x419

namespace Ref15x419
def rule := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 153, 156, 157, 158, 159, 165, 167, 169, 170, 171, 172, 173, 178, 179, 182, 183, 185, 186]
def split : Second.Split 13 := ⟨2,5,13,8,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000100000000100200000000100200300400000000000000000100000100000100200300400500000000000000100200000100000100200300000100200000000000000100000000000000000000000100200300000000100000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 153, 156, 157, 158, 159, 165, 167, 169, 170, 171, 172, 173, 178, 179, 182, 183, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 153, 156, 157, 158, 159, 165, 167, 169, 170, 171, 172, 173, 178, 179, 182, 183, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 4447 (start 13) gridRef15x419 := runRef15x419

theorem grid : Lift.gate 189 13 13 frame split 42707
    (Carrier.stop 189 schedule gridRef15x419) = true := by decide +kernel

theorem entered : Lift.Entry rule 42707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,32,32⟩ 188 13 42707
    (Carrier.stop 189 schedule gridRef15x419) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42707 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 153, 156, 157, 158, 159, 165, 167, 169, 170, 171, 172, 173, 178, 179, 182, 183, 185, 186]

theorem transferred : RawEntry witness split 42707 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42707 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42707+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42707 frame ∧
      Highway (fun i => orbit v (42707+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x419
