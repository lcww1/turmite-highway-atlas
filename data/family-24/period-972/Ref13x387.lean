import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x387 234 0xc00000100000000000000000000100200300000000100000100200000000000100200300000000000000100000000100000000100000100200300400500600000000000100200300400000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 13834
#last_grid gridRef13x387 runRef13x387

namespace Ref13x387
def rule := Lift.literal 233 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 198, 200, 201, 203, 204, 206, 207, 208, 209, 213, 214, 215, 218, 220, 221, 225, 226, 227, 228, 229, 230, 232]
def split : Second.Split 11 := ⟨3,2,3,5,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000100000000000000000000100200300000000100000100200000000000100200300000000000000100000000100000000100000100200300400500600000000000100200300400000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 198, 200, 201, 203, 204, 206, 207, 208, 209, 213, 214, 215, 218, 220, 221, 225, 226, 227, 228, 229, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=233) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 198, 200, 201, 203, 204, 206, 207, 208, 209, 213, 214, 215, 218, 220, 221, 225, 226, 227, 228, 229, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 13834 (start 27) gridRef13x387 := runRef13x387

theorem grid : Lift.gate 234 18 27 frame split 110990
    (Carrier.stop 234 schedule gridRef13x387) = true := by decide +kernel

theorem entered : Lift.Entry rule 110990 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-29,47,60⟩ 233 27 110990
    (Carrier.stop 234 schedule gridRef13x387) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110990 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110990 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 198, 200, 201, 203, 204, 206, 207, 208, 209, 213, 214, 215, 218, 220, 221, 225, 226, 227, 228, 229, 230, 232]

theorem transferred : RawEntry witness split 110990 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110990 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110990 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=110990) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110990+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=110990) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110990 frame ∧
      Highway (fun i => orbit v (110990+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x387
