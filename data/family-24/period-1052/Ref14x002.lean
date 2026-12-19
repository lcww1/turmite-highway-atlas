import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x002 220 0xd00000000000100200300000100000100200300400000100000000000100000100000000000000100200000000100200300400000100000100000100200300000100000100200300000000100000100200000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 4860
#last_grid gridRef14x002 runRef14x002

namespace Ref14x002
def rule := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 149, 162, 164, 165, 168, 170, 171, 175, 177, 181, 183, 185, 190, 191, 194, 195, 196, 197, 199, 201, 202, 203, 205, 210, 212, 216, 217, 218]
def split : Second.Split 12 := ⟨9,10,10,0,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,17),.north⟩
def schedule := 0xd00000000000100200300000100000100200300400000100000000000100000100000000000000100200000000100200300400000100000100000100200300000100000100200300000000100000100200000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 149, 162, 164, 165, 168, 170, 171, 175, 177, 181, 183, 185, 190, 191, 194, 195, 196, 197, 199, 201, 202, 203, 205, 210, 212, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=219) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 149, 162, 164, 165, 168, 170, 171, 175, 177, 181, 183, 185, 190, 191, 194, 195, 196, 197, 199, 201, 202, 203, 205, 210, 212, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 4860 (start 26) gridRef14x002 := runRef14x002

theorem grid : Lift.gate 220 13 26 frame split 49283
    (Carrier.stop 220 schedule gridRef14x002) = true := by decide +kernel

theorem entered : Lift.Entry rule 49283 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-25,38,44⟩ 219 26 49283
    (Carrier.stop 220 schedule gridRef14x002) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49283 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49283 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 149, 162, 164, 165, 168, 170, 171, 175, 177, 181, 183, 185, 190, 191, 194, 195, 196, 197, 199, 201, 202, 203, 205, 210, 212, 216, 217, 218]

theorem transferred : RawEntry witness split 49283 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49283 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49283 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=49283) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49283+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=49283) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49283 frame ∧
      Highway (fun i => orbit v (49283+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x002
