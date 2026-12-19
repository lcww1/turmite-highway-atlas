import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x074 180 0xc00d00000100000000000000000000100000100200000100000000000100200000100200300400500600000000100200300400000000000100000100000000000100200300000100000100200300000100200000000000100200300400000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3661
#last_grid gridRef13x074 runRef13x074

namespace Ref13x074
def rule := Lift.literal 179 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 122, 123, 124, 127, 131, 133, 137, 138, 139, 141, 143, 144, 145, 150, 151, 158, 161, 162, 163, 165, 168, 170, 171, 172, 173, 174, 175, 177]
def split : Second.Split 11 := ⟨0,6,2,8,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xc00d00000100000000000000000000100000100200000100000000000100200000100200300400500600000000100200300400000000000100000100000000000100200300000100000100200300000100200000000000100200300400000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 122, 123, 124, 127, 131, 133, 137, 138, 139, 141, 143, 144, 145, 150, 151, 158, 161, 162, 163, 165, 168, 170, 171, 172, 173, 174, 175, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 122, 123, 124, 127, 131, 133, 137, 138, 139, 141, 143, 144, 145, 150, 151, 158, 161, 162, 163, 165, 168, 170, 171, 172, 173, 174, 175, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 3661 (start 17) gridRef13x074 := runRef13x074

theorem grid : Lift.gate 180 14 17 frame split 33395
    (Carrier.stop 180 schedule gridRef13x074) = true := by decide +kernel

theorem entered : Lift.Entry rule 33395 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,31,31⟩ 179 17 33395
    (Carrier.stop 180 schedule gridRef13x074) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33395 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33395 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 122, 123, 124, 127, 131, 133, 137, 138, 139, 141, 143, 144, 145, 150, 151, 158, 161, 162, 163, 165, 168, 170, 171, 172, 173, 174, 175, 177]

theorem transferred : RawEntry witness split 33395 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33395 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33395 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33395) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33395+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33395) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33395 frame ∧
      Highway (fun i => orbit v (33395+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x074
