import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x812 165 0xe00000100200300000000100000000000000100200000000100200300000100000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 1858
#last_grid gridRef15x812 runRef15x812

namespace Ref15x812
def rule := Lift.literal 164 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 149, 150, 153, 154, 155, 156, 158, 159, 163]
def split : Second.Split 13 := ⟨4,10,0,6,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000100200300000000100000000000000100200000000100200300000100000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 149, 150, 153, 154, 155, 156, 158, 159, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=164) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 149, 150, 153, 154, 155, 156, 158, 159, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 1858 (start 11) gridRef15x812 := runRef15x812

theorem grid : Lift.gate 165 20 11 frame split 26610
    (Carrier.stop 165 schedule gridRef15x812) = true := by decide +kernel

theorem entered : Lift.Entry rule 26610 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,34,33⟩ 164 11 26610
    (Carrier.stop 165 schedule gridRef15x812) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26610 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26610 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 149, 150, 153, 154, 155, 156, 158, 159, 163]

theorem transferred : RawEntry witness split 26610 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26610 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26610 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26610) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26610+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26610) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26610 frame ∧
      Highway (fun i => orbit v (26610+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x812
