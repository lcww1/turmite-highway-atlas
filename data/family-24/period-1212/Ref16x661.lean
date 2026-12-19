import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x661 204 0xf00000100200000000000100000100000000100200300000100200300000100200300400000100200000000000000000000000000000100000100200300400500600700800000000000000100000100200300400000100000000000100000100200300000100200300400000100000100200300000000100200300400000100000000000100000000100000100200000000000100000100200000100000100200000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 9118
#last_grid gridRef16x661 runRef16x661

namespace Ref16x661
def rule := Lift.literal 203 [14, 30, 46, 62, 78, 94, 96, 99, 101, 104, 106, 107, 108, 111, 113, 114, 116, 117, 118, 120, 125, 126, 130, 132, 137, 141, 143, 144, 145, 147, 152, 154, 155, 156, 157, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 179, 184, 188, 192, 193, 195, 197, 198, 199, 202]
def split : Second.Split 14 := ⟨3,5,1,8,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-7),.east⟩
def schedule := 0xf00000100200000000000100000100000000100200300000100200300000100200300400000100200000000000000000000000000000100000100200300400500600700800000000000000100000100200300400000100000000000100000100200300000100200300400000100000100200300000000100200300400000100000000000100000000100000100200000000000100000100200000100000100200000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[14, 30, 46, 62, 78, 94, 96, 99, 101, 104, 106, 107, 108, 111, 113, 114, 116, 117, 118, 120, 125, 126, 130, 132, 137, 141, 143, 144, 145, 147, 152, 154, 155, 156, 157, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 179, 184, 188, 192, 193, 195, 197, 198, 199, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=203) (rs:=[14, 30, 46, 62, 78, 94, 96, 99, 101, 104, 106, 107, 108, 111, 113, 114, 116, 117, 118, 120, 125, 126, 130, 132, 137, 141, 143, 144, 145, 147, 152, 154, 155, 156, 157, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 179, 184, 188, 192, 193, 195, 197, 198, 199, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 9118 (start 21) gridRef16x661 := runRef16x661

theorem grid : Lift.gate 204 20 21 frame split 73954
    (Carrier.stop 204 schedule gridRef16x661) = true := by decide +kernel

theorem entered : Lift.Entry rule 73954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,32,44⟩ 203 21 73954
    (Carrier.stop 204 schedule gridRef16x661) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73954 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [14, 30, 46, 62, 78, 94, 96, 99, 101, 104, 106, 107, 108, 111, 113, 114, 116, 117, 118, 120, 125, 126, 130, 132, 137, 141, 143, 144, 145, 147, 152, 154, 155, 156, 157, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 179, 184, 188, 192, 193, 195, 197, 198, 199, 202]

theorem transferred : RawEntry witness split 73954 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73954 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73954+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73954 frame ∧
      Highway (fun i => orbit v (73954+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x661
