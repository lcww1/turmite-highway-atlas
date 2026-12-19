import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x155 171 0xd00000000000000100200300400000100200000000000100000000100000000000100000100000000100000100000000100000000000000100000000100200000000100000000100200300000100000000000000100000100200300400500000100200000000000100200000100200300400500000100200300000000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 30 "" 16384 5411
#last_grid gridRef14x155 runRef14x155

namespace Ref14x155
def rule := Lift.literal 170 [12, 26, 40, 54, 68, 84, 87, 88, 89, 93, 99, 102, 103, 104, 107, 113, 115, 116, 117, 118, 120, 124, 125, 127, 128, 131, 132, 134, 135, 136, 137, 139, 140, 142, 144, 145, 147, 149, 150, 151, 153, 154, 156, 157, 158, 161, 166, 167, 168, 169]
def split : Second.Split 12 := ⟨8,10,0,1,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,19),.west⟩
def schedule := 0xd00000000000000100200300400000100200000000000100000000100000000000100000100000000100000100000000100000000000000100000000100200000000100000000100200300000100000000000000100000100200300400500000100200000000000100200000100200300400500000100200300000000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[12, 26, 40, 54, 68, 84, 87, 88, 89, 93, 99, 102, 103, 104, 107, 113, 115, 116, 117, 118, 120, 124, 125, 127, 128, 131, 132, 134, 135, 136, 137, 139, 140, 142, 144, 145, 147, 149, 150, 151, 153, 154, 156, 157, 158, 161, 166, 167, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=170) (rs:=[12, 26, 40, 54, 68, 84, 87, 88, 89, 93, 99, 102, 103, 104, 107, 113, 115, 116, 117, 118, 120, 124, 125, 127, 128, 131, 132, 134, 135, 136, 137, 139, 140, 142, 144, 145, 147, 149, 150, 151, 153, 154, 156, 157, 158, 161, 166, 167, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 5411 (start 30) gridRef14x155 := runRef14x155

theorem grid : Lift.gate 171 21 30 frame split 66630
    (Carrier.stop 171 schedule gridRef14x155) = true := by decide +kernel

theorem entered : Lift.Entry rule 66630 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-18,49,47⟩ 170 30 66630
    (Carrier.stop 171 schedule gridRef14x155) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66630 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66630 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [12, 26, 40, 54, 68, 84, 87, 88, 89, 93, 99, 102, 103, 104, 107, 113, 115, 116, 117, 118, 120, 124, 125, 127, 128, 131, 132, 134, 135, 136, 137, 139, 140, 142, 144, 145, 147, 149, 150, 151, 153, 154, 156, 157, 158, 161, 166, 167, 168, 169]

theorem transferred : RawEntry witness split 66630 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66630 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66630 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=66630) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66630+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=66630) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66630 frame ∧
      Highway (fun i => orbit v (66630+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x155
