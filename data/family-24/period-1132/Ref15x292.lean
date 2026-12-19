import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x292 206 0xe00f00000100200300400500600700800900a00b00c00d00000000000100200000100200300400500000000000000100000100200300000100200000000100000100200000100000100200300000100200300000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 4067
#last_grid gridRef15x292 runRef15x292

namespace Ref15x292
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 158, 160, 163, 165, 166, 169, 173, 175, 176, 177, 178, 184, 187, 188, 189, 203]
def split : Second.Split 13 := ⟨1,8,12,9,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xe00f00000100200300400500600700800900a00b00c00d00000000000100200000100200300400500000000000000100000100200300000100200000000100000100200000100000100200300000100200300000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 158, 160, 163, 165, 166, 169, 173, 175, 176, 177, 178, 184, 187, 188, 189, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 158, 160, 163, 165, 166, 169, 173, 175, 176, 177, 178, 184, 187, 188, 189, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 4067 (start 16) gridRef15x292 := runRef15x292

theorem grid : Lift.gate 206 20 16 frame split 45736
    (Carrier.stop 206 schedule gridRef15x292) = true := by decide +kernel

theorem entered : Lift.Entry rule 45736 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,39,36⟩ 205 16 45736
    (Carrier.stop 206 schedule gridRef15x292) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45736 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45736 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 158, 160, 163, 165, 166, 169, 173, 175, 176, 177, 178, 184, 187, 188, 189]

theorem transferred : RawEntry witness split 45736 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45736 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45736 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45736) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45736+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45736) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45736 frame ∧
      Highway (fun i => orbit v (45736+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x292
