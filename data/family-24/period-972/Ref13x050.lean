import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x050 183 0xc00d00e00f00000000100200300400000000100200000000000000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000100000100000000100200300000000000100200300400500000000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 6153
#last_grid gridRef13x050 runRef13x050

namespace Ref13x050
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 76, 77, 78, 80, 81, 82, 88, 89, 90, 94, 95, 97, 99, 100, 101, 102, 104, 117, 130, 143, 156, 164, 165, 166, 167, 168, 171, 172, 177, 178]
def split : Second.Split 11 := ⟨0,4,2,8,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-15),.south⟩
def schedule := 0xc00d00e00f00000000100200300400000000100200000000000000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000100000100000000100200300000000000100200300400500000000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 80, 81, 82, 88, 89, 90, 94, 95, 97, 99, 100, 101, 102, 104, 117, 130, 143, 156, 164, 165, 166, 167, 168, 171, 172, 177, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 80, 81, 82, 88, 89, 90, 94, 95, 97, 99, 100, 101, 102, 104, 117, 130, 143, 156, 164, 165, 166, 167, 168, 171, 172, 177, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 6153 (start 25) gridRef13x050 := runRef13x050

theorem grid : Lift.gate 183 13 25 frame split 54043
    (Carrier.stop 183 schedule gridRef13x050) = true := by decide +kernel

theorem entered : Lift.Entry rule 54043 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,36,37⟩ 182 25 54043
    (Carrier.stop 183 schedule gridRef13x050) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54043 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54043 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [11, 24, 37, 50, 63, 76, 77, 78, 80, 81, 82, 88, 89, 90, 94, 95, 97, 99, 100, 101, 102, 104, 117, 130, 143, 156, 164, 165, 166, 167, 168, 171, 172, 177, 178]

theorem transferred : RawEntry witness split 54043 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54043 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54043 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54043) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54043+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54043) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54043 frame ∧
      Highway (fun i => orbit v (54043+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x050
