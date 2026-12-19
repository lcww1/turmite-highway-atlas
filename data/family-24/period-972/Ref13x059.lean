import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x059 193 0xc00000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100200300000100200300400000100200300000000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 4986
#last_grid gridRef13x059 runRef13x059

namespace Ref13x059
def rule := Lift.literal 192 [11, 24, 37, 50, 63, 80, 82, 83, 84, 85, 86, 90, 95, 99, 102, 104, 105, 117, 130, 143, 156, 169, 186, 188, 189, 190, 191]
def split : Second.Split 11 := ⟨0,4,11,8,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(29,3),.east⟩
def schedule := 0xc00000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100200300000100200300400000100200300000000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[11, 24, 37, 50, 63, 80, 82, 83, 84, 85, 86, 90, 95, 99, 102, 104, 105, 117, 130, 143, 156, 169, 186, 188, 189, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=192) (rs:=[11, 24, 37, 50, 63, 80, 82, 83, 84, 85, 86, 90, 95, 99, 102, 104, 105, 117, 130, 143, 156, 169, 186, 188, 189, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 4986 (start 19) gridRef13x059 := runRef13x059

theorem grid : Lift.gate 193 31 19 frame split 56338
    (Carrier.stop 193 schedule gridRef13x059) = true := by decide +kernel

theorem entered : Lift.Entry rule 56338 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-16,46,41⟩ 192 19 56338
    (Carrier.stop 193 schedule gridRef13x059) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56338 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56338 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 80, 82, 83, 84, 85, 86, 90, 95, 99, 102, 104, 105]

theorem transferred : RawEntry witness split 56338 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56338 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56338 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56338) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56338+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56338) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56338 frame ∧
      Highway (fun i => orbit v (56338+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x059
