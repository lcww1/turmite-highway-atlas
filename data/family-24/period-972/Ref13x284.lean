import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x284 222 0xc00d00000100000100000100000000100200000100200000100200000100200300000100000000000100200000000000100000000100000000100000000100000000100000000000100000000100000100200000000100000100200000100200300400500000100200000000000100000100000100200000000100200000100200300000100000100000000100200300000100200300400500000100200000000100200000000000000000100200300400000100000100000000100200000100200000000100200300400500600000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 6079
#last_grid gridRef13x284 runRef13x284

namespace Ref13x284
def rule := Lift.literal 221 [11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 154, 160, 163, 165, 166, 169, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 185, 187, 188, 190, 191, 192, 195, 196, 197, 199, 203, 206, 209, 212, 213, 215, 217, 219]
def split : Second.Split 11 := ⟨6,6,3,2,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,17),.west⟩
def schedule := 0xc00d00000100000100000100000000100200000100200000100200000100200300000100000000000100200000000000100000000100000000100000000100000000100000000000100000000100000100200000000100000100200000100200300400500000100200000000000100000100000100200000000100200000100200300000100000100000000100200300000100200300400500000100200000000100200000000000000000100200300400000100000100000000100200000100200000000100200300400500600000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 154, 160, 163, 165, 166, 169, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 185, 187, 188, 190, 191, 192, 195, 196, 197, 199, 203, 206, 209, 212, 213, 215, 217, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=221) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 154, 160, 163, 165, 166, 169, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 185, 187, 188, 190, 191, 192, 195, 196, 197, 199, 203, 206, 209, 212, 213, 215, 217, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 6079 (start 16) gridRef13x284 := runRef13x284

theorem grid : Lift.gate 222 18 16 frame split 50918
    (Carrier.stop 222 schedule gridRef13x284) = true := by decide +kernel

theorem entered : Lift.Entry rule 50918 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-10,35,34⟩ 221 16 50918
    (Carrier.stop 222 schedule gridRef13x284) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50918 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50918 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 154, 160, 163, 165, 166, 169, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 185, 187, 188, 190, 191, 192, 195, 196, 197, 199, 203, 206, 209, 212, 213, 215, 217, 219]

theorem transferred : RawEntry witness split 50918 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50918 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50918 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50918) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50918+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50918) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50918 frame ∧
      Highway (fun i => orbit v (50918+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x284
