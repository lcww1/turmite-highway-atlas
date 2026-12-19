import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x684 191 0xe00000000000100000000000100000000100000000000000100000000100200000000100200300400000100000000100000000100200000100200000000000000000000100000000100200000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3268
#last_grid gridRef15x684 runRef15x684

namespace Ref15x684
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 143, 144, 146, 147, 148, 149, 150, 151, 154, 157, 158, 160, 161, 163, 168, 169, 172, 173, 175, 176, 177, 178, 180, 181, 183, 184, 185, 187, 188, 189]
def split : Second.Split 13 := ⟨6,11,1,4,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000000000100000000000100000000100000000000000100000000100200000000100200300400000100000000100000000100200000100200000000000000000000100000000100200000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 143, 144, 146, 147, 148, 149, 150, 151, 154, 157, 158, 160, 161, 163, 168, 169, 172, 173, 175, 176, 177, 178, 180, 181, 183, 184, 185, 187, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 143, 144, 146, 147, 148, 149, 150, 151, 154, 157, 158, 160, 161, 163, 168, 169, 172, 173, 175, 176, 177, 178, 180, 181, 183, 184, 185, 187, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 3268 (start 11) gridRef15x684 := runRef15x684

theorem grid : Lift.gate 191 20 11 frame split 36046
    (Carrier.stop 191 schedule gridRef15x684) = true := by decide +kernel

theorem entered : Lift.Entry rule 36046 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,35,33⟩ 190 11 36046
    (Carrier.stop 191 schedule gridRef15x684) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36046 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36046 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 143, 144, 146, 147, 148, 149, 150, 151, 154, 157, 158, 160, 161, 163, 168, 169, 172, 173, 175, 176, 177, 178, 180, 181, 183, 184, 185, 187, 188, 189]

theorem transferred : RawEntry witness split 36046 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36046 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36046 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36046) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36046+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36046) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36046 frame ∧
      Highway (fun i => orbit v (36046+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x684
