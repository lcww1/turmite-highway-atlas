import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x080 236 0xc00d00e00f00000000100000000100000000100200300000100200300400000100000000000000000100000100000100200000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 11269
#last_grid gridRef13x080 runRef13x080

namespace Ref13x080
def rule := Lift.literal 235 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 205, 207, 209, 210, 211, 212, 213, 215, 220, 224, 225, 227, 228, 230, 231]
def split : Second.Split 11 := ⟨0,6,8,8,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00d00e00f00000000100000000100000000100200300000100200300400000100000000000000000100000100000100200000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 205, 207, 209, 210, 211, 212, 213, 215, 220, 224, 225, 227, 228, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=235) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 205, 207, 209, 210, 211, 212, 213, 215, 220, 224, 225, 227, 228, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 11269 (start 26) gridRef13x080 := runRef13x080

theorem grid : Lift.gate 236 19 26 frame split 99688
    (Carrier.stop 236 schedule gridRef13x080) = true := by decide +kernel

theorem entered : Lift.Entry rule 99688 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-23,43,53⟩ 235 26 99688
    (Carrier.stop 236 schedule gridRef13x080) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99688 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99688 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 205, 207, 209, 210, 211, 212, 213, 215, 220, 224, 225, 227, 228, 230, 231]

theorem transferred : RawEntry witness split 99688 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99688 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99688 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=99688) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99688+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=99688) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99688 frame ∧
      Highway (fun i => orbit v (99688+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x080
