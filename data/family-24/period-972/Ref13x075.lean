import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x075 235 0xc00d00000100000100000100000100200300400000000000000100200000000100200000000100000100000000100000100000100200300000100000000000100200000000100000000100000100000100200000100000100000000000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 9203
#last_grid gridRef13x075 runRef13x075

namespace Ref13x075
def rule := Lift.literal 234 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 172, 173, 174, 175, 177, 179, 182, 184, 186, 187, 189, 190, 193, 194, 195, 197, 201, 203, 205, 206, 208, 210, 211, 214, 215, 218, 219, 220, 221, 226, 228, 230, 232]
def split : Second.Split 11 := ⟨8,3,8,0,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00d00000100000100000100000100200300400000000000000100200000000100200000000100000100000000100000100000100200300000100000000000100200000000100000000100000100000100200000100000100000000000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 172, 173, 174, 175, 177, 179, 182, 184, 186, 187, 189, 190, 193, 194, 195, 197, 201, 203, 205, 206, 208, 210, 211, 214, 215, 218, 219, 220, 221, 226, 228, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 172, 173, 174, 175, 177, 179, 182, 184, 186, 187, 189, 190, 193, 194, 195, 197, 201, 203, 205, 206, 208, 210, 211, 214, 215, 218, 219, 220, 221, 226, 228, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 9203 (start 29) gridRef13x075 := runRef13x075

theorem grid : Lift.gate 235 20 29 frame split 87488
    (Carrier.stop 235 schedule gridRef13x075) = true := by decide +kernel

theorem entered : Lift.Entry rule 87488 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-24,45,53⟩ 234 29 87488
    (Carrier.stop 235 schedule gridRef13x075) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87488 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87488 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 172, 173, 174, 175, 177, 179, 182, 184, 186, 187, 189, 190, 193, 194, 195, 197, 201, 203, 205, 206, 208, 210, 211, 214, 215, 218, 219, 220, 221, 226, 228, 230, 232]

theorem transferred : RawEntry witness split 87488 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87488 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87488 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=87488) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87488+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=87488) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87488 frame ∧
      Highway (fun i => orbit v (87488+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x075
