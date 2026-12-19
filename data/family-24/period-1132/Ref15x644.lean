import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x644 195 0xe00f01001101200000000000000000100200000000100000100000000000000000000000100000000100000100200000000000100200000100000100200300000100200000000100200000100000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2530
#last_grid gridRef15x644 runRef15x644

namespace Ref15x644
def rule := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 148, 149, 152, 156, 158, 161, 162, 163, 166, 168, 169, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 185, 186, 187, 188, 189]
def split : Second.Split 13 := ⟨3,10,0,7,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f01001101200000000000000000100200000000100000100000000000000000000000100000000100000100200000000000100200000100000100200300000100200000000100200000100000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 148, 149, 152, 156, 158, 161, 162, 163, 166, 168, 169, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 185, 186, 187, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 148, 149, 152, 156, 158, 161, 162, 163, 166, 168, 169, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 185, 186, 187, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 2530 (start 11) gridRef15x644 := runRef15x644

theorem grid : Lift.gate 195 20 11 frame split 30946
    (Carrier.stop 195 schedule gridRef15x644) = true := by decide +kernel

theorem entered : Lift.Entry rule 30946 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,34,33⟩ 194 11 30946
    (Carrier.stop 195 schedule gridRef15x644) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30946 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30946 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 145, 148, 149, 152, 156, 158, 161, 162, 163, 166, 168, 169, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 185, 186, 187, 188, 189]

theorem transferred : RawEntry witness split 30946 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30946 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30946 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30946) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30946+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30946) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30946 frame ∧
      Highway (fun i => orbit v (30946+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x644
