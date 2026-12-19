import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x021 218 0xd00000000000000100200000000000000000100000100000100000100200300400500000100200000100200000000000100200300400500000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 12312
#last_grid gridRef14x021 runRef14x021

namespace Ref14x021
def rule := Lift.literal 217 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 186, 187, 188, 191, 194, 200, 202, 204, 206, 207, 208, 209, 210, 213, 214, 215, 216]
def split : Second.Split 12 := ⟨9,9,4,0,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-22),.south⟩
def schedule := 0xd00000000000000100200000000000000000100000100000100000100200300400500000100200000100200000000000100200300400500000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 186, 187, 188, 191, 194, 200, 202, 204, 206, 207, 208, 209, 210, 213, 214, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=217) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 186, 187, 188, 191, 194, 200, 202, 204, 206, 207, 208, 209, 210, 213, 214, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 12312 (start 21) gridRef14x021 := runRef14x021

theorem grid : Lift.gate 218 17 21 frame split 98441
    (Carrier.stop 218 schedule gridRef14x021) = true := by decide +kernel

theorem entered : Lift.Entry rule 98441 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-27,43,51⟩ 217 21 98441
    (Carrier.stop 218 schedule gridRef14x021) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98441 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98441 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 186, 187, 188, 191, 194, 200, 202, 204, 206, 207, 208, 209, 210, 213, 214, 215, 216]

theorem transferred : RawEntry witness split 98441 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98441 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98441 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=98441) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98441+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=98441) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98441 frame ∧
      Highway (fun i => orbit v (98441+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x021
