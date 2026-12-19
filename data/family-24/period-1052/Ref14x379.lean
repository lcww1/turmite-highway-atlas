import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x379 198 0xd00000100200300000100000100200000100200000100200300400500600700800000100000000000100000100000100200000100000000100000100000100200000000100200000000100200300000100000000100200300000100200000000100200300400500600700000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 16502
#last_grid gridRef14x379 runRef14x379

namespace Ref14x379
def rule := Lift.literal 197 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 134, 135, 138, 142, 143, 145, 149, 150, 153, 154, 157, 159, 161, 162, 164, 167, 169, 171, 172, 173, 175, 184, 187, 190, 192, 196]
def split : Second.Split 12 := ⟨2,7,2,7,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(37,-5),.east⟩
def schedule := 0xd00000100200300000100000100200000100200000100200300400500600700800000100000000000100000100000100200000100000000100000100000100200000000100200000000100200300000100000000100200300000100200000000100200300400500600700000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 134, 135, 138, 142, 143, 145, 149, 150, 153, 154, 157, 159, 161, 162, 164, 167, 169, 171, 172, 173, 175, 184, 187, 190, 192, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=197) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 134, 135, 138, 142, 143, 145, 149, 150, 153, 154, 157, 159, 161, 162, 164, 167, 169, 171, 172, 173, 175, 184, 187, 190, 192, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 16502 (start 19) gridRef14x379 := runRef14x379

theorem grid : Lift.gate 198 40 19 frame split 120318
    (Carrier.stop 198 schedule gridRef14x379) = true := by decide +kernel

theorem entered : Lift.Entry rule 120318 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-33,54,52⟩ 197 19 120318
    (Carrier.stop 198 schedule gridRef14x379) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 120318 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 120318 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 134, 135, 138, 142, 143, 145, 149, 150, 153, 154, 157, 159, 161, 162, 164, 167, 169, 171, 172, 173, 175, 184, 187, 190, 192, 196]

theorem transferred : RawEntry witness split 120318 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 120318 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 120318 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=120318) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (120318+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=120318) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 120318 frame ∧
      Highway (fun i => orbit v (120318+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x379
