import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x399 240 0xc00000100200300400000000100000100000000100000100000100200000000100200300400000100200000000100200000100200300000100200300000100000000100000000100200000100200000000100200000100200000100000000100200300400000100200300000100000000000000000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 14110
#last_grid gridRef13x399 runRef13x399

namespace Ref13x399
def rule := Lift.literal 239 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 194, 196, 197, 199, 203, 207, 210, 211, 214, 219, 220, 223, 225, 227, 228, 230, 232, 233, 238]
def split : Second.Split 11 := ⟨3,3,3,5,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-25),.east⟩
def schedule := 0xc00000100200300400000000100000100000000100000100000100200000000100200300400000100200000000100200000100200300000100200300000100000000100000000100200000100200000000100200000100200000100000000100200300400000100200300000100000000000000000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 194, 196, 197, 199, 203, 207, 210, 211, 214, 219, 220, 223, 225, 227, 228, 230, 232, 233, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 194, 196, 197, 199, 203, 207, 210, 211, 214, 219, 220, 223, 225, 227, 228, 230, 232, 233, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 14110 (start 33) gridRef13x399 := runRef13x399

theorem grid : Lift.gate 240 17 33 frame split 109870
    (Carrier.stop 240 schedule gridRef13x399) = true := by decide +kernel

theorem entered : Lift.Entry rule 109870 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-30,50,51⟩ 239 33 109870
    (Carrier.stop 240 schedule gridRef13x399) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109870 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109870 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 194, 196, 197, 199, 203, 207, 210, 211, 214, 219, 220, 223, 225, 227, 228, 230, 232, 233, 238]

theorem transferred : RawEntry witness split 109870 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109870 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109870 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109870) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109870+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109870) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109870 frame ∧
      Highway (fun i => orbit v (109870+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x399
