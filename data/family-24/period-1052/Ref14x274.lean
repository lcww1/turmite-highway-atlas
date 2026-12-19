import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x274 209 0xd00000000000100000000000000000100000000000000100200300000000000100000000000100200000100200300000100200000100200300000000100000100200000000000100200000000000100000100200000100200000000000100200000100200300400000000100200000000000100000100200300000000100000000000100200300400500000100000100000100200300000000000100200300400000000000000100200300000100000000100200000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 12715
#last_grid gridRef14x274 runRef14x274

namespace Ref14x274
def rule := Lift.literal 208 [12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 181, 184, 185, 186, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 202, 203, 205, 206, 207]
def split : Second.Split 12 := ⟨8,0,11,1,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-21),.south⟩
def schedule := 0xd00000000000100000000000000000100000000000000100200300000000000100000000000100200000100200300000100200000100200300000000100000100200000000000100200000000000100000100200000100200000000000100200000100200300400000000100200000000000100000100200300000000100000000000100200300400500000100000100000100200300000000000100200300400000000000000100200300000100000000100200000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 181, 184, 185, 186, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 202, 203, 205, 206, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=208) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 181, 184, 185, 186, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 202, 203, 205, 206, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 12715 (start 28) gridRef14x274 := runRef14x274

theorem grid : Lift.gate 209 15 28 frame split 98367
    (Carrier.stop 209 schedule gridRef14x274) = true := by decide +kernel

theorem entered : Lift.Entry rule 98367 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-24,50,50⟩ 208 28 98367
    (Carrier.stop 209 schedule gridRef14x274) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98367 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98367 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 181, 184, 185, 186, 188, 189, 190, 194, 195, 196, 197, 199, 200, 201, 202, 203, 205, 206, 207]

theorem transferred : RawEntry witness split 98367 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98367 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98367 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=98367) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98367+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=98367) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98367 frame ∧
      Highway (fun i => orbit v (98367+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x274
