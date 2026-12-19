import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x179 183 0xc00000100200000000100200300400000100000000100200000100000100200000100000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000100200000100200000000100200000000100200300400500000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2441
#last_grid gridRef13x179 runRef13x179

namespace Ref13x179
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 85, 86, 89, 90, 93, 96, 97, 101, 102, 105, 117, 130, 143, 156, 158, 159, 161, 164, 166, 169, 170, 172, 177, 178, 181]
def split : Second.Split 11 := ⟨1,4,11,7,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100200000000100200300400000100000000100200000100000100200000100000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000100200000100200000000100200000000100200300400500000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 85, 86, 89, 90, 93, 96, 97, 101, 102, 105, 117, 130, 143, 156, 158, 159, 161, 164, 166, 169, 170, 172, 177, 178, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 85, 86, 89, 90, 93, 96, 97, 101, 102, 105, 117, 130, 143, 156, 158, 159, 161, 164, 166, 169, 170, 172, 177, 178, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 2441 (start 12) gridRef13x179 := runRef13x179

theorem grid : Lift.gate 183 13 12 frame split 23327
    (Carrier.stop 183 schedule gridRef13x179) = true := by decide +kernel

theorem entered : Lift.Entry rule 23327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,25,28⟩ 182 12 23327
    (Carrier.stop 183 schedule gridRef13x179) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23327 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 85, 86, 89, 90, 93, 96, 97, 101, 102, 105, 117, 130, 143, 156, 158, 159, 161, 164, 166, 169, 170, 172, 177, 178, 181]

theorem transferred : RawEntry witness split 23327 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23327 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=23327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23327+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=23327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23327 frame ∧
      Highway (fun i => orbit v (23327+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x179
