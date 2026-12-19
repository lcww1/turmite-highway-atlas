import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x195 236 0xc00000100000000100200000000100200300000000100000100200000100000100000000000100200000100000100200000100200000000100000000000000100000100000000100200000100000100200300000100200300400500000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 31 "" 16384 18099
#last_grid gridRef13x195 runRef13x195

namespace Ref13x195
def rule := Lift.literal 235 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 174, 180, 184, 186, 189, 190, 192, 194, 195, 196, 197, 199, 200, 203, 206, 208, 211, 212, 213, 215, 217, 220, 222, 223, 227, 228, 231, 232, 234]
def split : Second.Split 11 := ⟨7,3,8,1,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-26),.east⟩
def schedule := 0xc00000100000000100200000000100200300000000100000100200000100000100000000000100200000100000100200000100200000000100000000000000100000100000000100200000100000100200300000100200300400500000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 174, 180, 184, 186, 189, 190, 192, 194, 195, 196, 197, 199, 200, 203, 206, 208, 211, 212, 213, 215, 217, 220, 222, 223, 227, 228, 231, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=235) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 174, 180, 184, 186, 189, 190, 192, 194, 195, 196, 197, 199, 200, 203, 206, 208, 211, 212, 213, 215, 217, 220, 222, 223, 227, 228, 231, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 18099 (start 31) gridRef13x195 := runRef13x195

theorem grid : Lift.gate 236 19 31 frame split 137492
    (Carrier.stop 236 schedule gridRef13x195) = true := by decide +kernel

theorem entered : Lift.Entry rule 137492 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-33,48,62⟩ 235 31 137492
    (Carrier.stop 236 schedule gridRef13x195) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 137492 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 137492 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 174, 180, 184, 186, 189, 190, 192, 194, 195, 196, 197, 199, 200, 203, 206, 208, 211, 212, 213, 215, 217, 220, 222, 223, 227, 228, 231, 232, 234]

theorem transferred : RawEntry witness split 137492 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 137492 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 137492 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=137492) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (137492+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=137492) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 137492 frame ∧
      Highway (fun i => orbit v (137492+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x195
