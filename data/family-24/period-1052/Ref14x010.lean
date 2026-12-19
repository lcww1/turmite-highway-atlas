import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x010 171 0xd00000000100200300400000100200300400000100000000100200000100000000000100200300400500000000100200300000000100000100000000100000100000000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4544
#last_grid gridRef14x010 runRef14x010

namespace Ref14x010
def rule := Lift.literal 170 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 127, 129, 131, 132, 134, 136, 137, 141, 142, 148, 149, 150, 152, 155, 156, 158, 163, 168, 169]
def split : Second.Split 12 := ⟨0,0,10,9,10,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00000000100200300400000100200300400000100000000100200000100000000000100200300400500000000100200300000000100000100000000100000100000000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 127, 129, 131, 132, 134, 136, 137, 141, 142, 148, 149, 150, 152, 155, 156, 158, 163, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=170) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 127, 129, 131, 132, 134, 136, 137, 141, 142, 148, 149, 150, 152, 155, 156, 158, 163, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 4544 (start 15) gridRef14x010 := runRef14x010

theorem grid : Lift.gate 171 13 15 frame split 32261
    (Carrier.stop 171 schedule gridRef14x010) = true := by decide +kernel

theorem entered : Lift.Entry rule 32261 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,26,30⟩ 170 15 32261
    (Carrier.stop 171 schedule gridRef14x010) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32261 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32261 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 127, 129, 131, 132, 134, 136, 137, 141, 142, 148, 149, 150, 152, 155, 156, 158, 163, 168, 169]

theorem transferred : RawEntry witness split 32261 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32261 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32261 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32261) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32261+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32261) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32261 frame ∧
      Highway (fun i => orbit v (32261+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x010
