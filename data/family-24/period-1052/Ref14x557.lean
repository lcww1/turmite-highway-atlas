import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x557 200 0xd00000000000100000000000000000000100000100200300400500000000000100200300400000000000100000000000000000000000100000100200000000100200000100200000100200000100000100200300400000000000000000000100000000100000000100000100000000000100200000100000000100000000000000100000100200000000100200300400000100200300000100000100200000000100200300400500600000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 12407
#last_grid gridRef14x557 runRef14x557

namespace Ref14x557
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125, 126, 127, 129, 131, 132, 134, 135, 137, 138, 139, 140, 141, 142, 147, 149, 152, 155, 158, 159, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 179, 180, 181, 187, 189, 190, 191, 192, 193, 194, 196, 197, 198]
def split : Second.Split 12 := ⟨3,9,11,6,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,24),.north⟩
def schedule := 0xd00000000000100000000000000000000100000100200300400500000000000100200300400000000000100000000000000000000000100000100200000000100200000100200000100200000100000100200300400000000000000000000100000000100000000100000100000000000100200000100000000100000000000000100000100200000000100200300400000100200300000100000100200000000100200300400500600000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125, 126, 127, 129, 131, 132, 134, 135, 137, 138, 139, 140, 141, 142, 147, 149, 152, 155, 158, 159, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 179, 180, 181, 187, 189, 190, 191, 192, 193, 194, 196, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125, 126, 127, 129, 131, 132, 134, 135, 137, 138, 139, 140, 141, 142, 147, 149, 152, 155, 158, 159, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 179, 180, 181, 187, 189, 190, 191, 192, 193, 194, 196, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 12407 (start 18) gridRef14x557 := runRef14x557

theorem grid : Lift.gate 200 13 18 frame split 85909
    (Carrier.stop 200 schedule gridRef14x557) = true := by decide +kernel

theorem entered : Lift.Entry rule 85909 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,39,45⟩ 199 18 85909
    (Carrier.stop 200 schedule gridRef14x557) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85909 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85909 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125, 126, 127, 129, 131, 132, 134, 135, 137, 138, 139, 140, 141, 142, 147, 149, 152, 155, 158, 159, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 179, 180, 181, 187, 189, 190, 191, 192, 193, 194, 196, 197, 198]

theorem transferred : RawEntry witness split 85909 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85909 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85909 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85909) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85909+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85909) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85909 frame ∧
      Highway (fun i => orbit v (85909+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x557
