import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x623 201 0x1000000000000100200000100000100000000100200300000100000000000000100000100200300000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 8797
#last_grid gridRef17x623 runRef17x623

namespace Ref17x623
def rule := Lift.literal 200 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 178, 180, 181, 182, 183, 185, 189, 190, 192, 194, 197, 198, 199]
def split : Second.Split 15 := ⟨10,3,0,2,10,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-8),.east⟩
def schedule := 0x1000000000000100200000100000100000000100200300000100000000000000100000100200300000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 178, 180, 181, 182, 183, 185, 189, 190, 192, 194, 197, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=200) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 178, 180, 181, 182, 183, 185, 189, 190, 192, 194, 197, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 8797 (start 23) gridRef17x623 := runRef17x623

theorem grid : Lift.gate 201 18 23 frame split 63944
    (Carrier.stop 201 schedule gridRef17x623) = true := by decide +kernel

theorem entered : Lift.Entry rule 63944 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,40,33⟩ 200 23 63944
    (Carrier.stop 201 schedule gridRef17x623) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63944 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63944 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 178, 180, 181, 182, 183, 185, 189, 190, 192, 194, 197, 198, 199]

theorem transferred : RawEntry witness split 63944 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63944 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63944 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=63944) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63944+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=63944) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63944 frame ∧
      Highway (fun i => orbit v (63944+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x623
