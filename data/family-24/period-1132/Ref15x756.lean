import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x756 197 0xe00f00000100200300000100000000000000000100200300000100200000000100000100000000100200300400500000000000000100200000100200300400500600000000100000000000100200000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2538
#last_grid gridRef15x756 runRef15x756

namespace Ref15x756
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 159, 162, 163, 164, 165, 171, 172, 174, 176, 177, 180, 184, 185, 186, 187, 188, 190, 194]
def split : Second.Split 13 := ⟨4,6,0,6,5,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f00000100200300000100000000000000000100200300000100200000000100000100000000100200300400500000000000000100200000100200300400500600000000100000000000100200000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 159, 162, 163, 164, 165, 171, 172, 174, 176, 177, 180, 184, 185, 186, 187, 188, 190, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 159, 162, 163, 164, 165, 171, 172, 174, 176, 177, 180, 184, 185, 186, 187, 188, 190, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 2538 (start 11) gridRef15x756 := runRef15x756

theorem grid : Lift.gate 197 20 11 frame split 30366
    (Carrier.stop 197 schedule gridRef15x756) = true := by decide +kernel

theorem entered : Lift.Entry rule 30366 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,34,33⟩ 196 11 30366
    (Carrier.stop 197 schedule gridRef15x756) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30366 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30366 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 159, 162, 163, 164, 165, 171, 172, 174, 176, 177, 180, 184, 185, 186, 187, 188, 190, 194]

theorem transferred : RawEntry witness split 30366 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30366 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30366 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30366) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30366+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30366) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30366 frame ∧
      Highway (fun i => orbit v (30366+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x756
