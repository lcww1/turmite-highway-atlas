import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x283 213 0xd00e00f01000000000000100200000000000100200300000000100200300400000100200000000000100200300000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 16350
#last_grid gridRef14x283 runRef14x283

namespace Ref14x283
def rule := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 186, 187, 188, 191, 196, 197, 201, 202, 203, 206, 207, 208]
def split : Second.Split 12 := ⟨1,10,10,8,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-27),.east⟩
def schedule := 0xd00e00f01000000000000100200000000000100200300000000100200300400000100200000000000100200300000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 186, 187, 188, 191, 196, 197, 201, 202, 203, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 186, 187, 188, 191, 196, 197, 201, 202, 203, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 16350 (start 21) gridRef14x283 := runRef14x283

theorem grid : Lift.gate 213 15 21 frame split 126266
    (Carrier.stop 213 schedule gridRef14x283) = true := by decide +kernel

theorem entered : Lift.Entry rule 126266 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-30,47,72⟩ 212 21 126266
    (Carrier.stop 213 schedule gridRef14x283) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 126266 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 126266 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 186, 187, 188, 191, 196, 197, 201, 202, 203, 206, 207, 208]

theorem transferred : RawEntry witness split 126266 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 126266 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 126266 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=126266) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (126266+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=126266) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 126266 frame ∧
      Highway (fun i => orbit v (126266+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x283
