import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x300 177 0xd00e00f01000000000000100000100200300000000100200000100200300400000100200300400500600000000100000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2994
#last_grid gridRef14x300 runRef14x300

namespace Ref14x300
def rule := Lift.literal 176 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 147, 148, 155, 160, 163, 164, 168, 170, 171, 172]
def split : Second.Split 12 := ⟨7,9,11,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xd00e00f01000000000000100000100200300000000100200000100200300400000100200300400500600000000100000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 147, 148, 155, 160, 163, 164, 168, 170, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=176) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 147, 148, 155, 160, 163, 164, 168, 170, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 2994 (start 11) gridRef14x300 := runRef14x300

theorem grid : Lift.gate 177 22 11 frame split 30290
    (Carrier.stop 177 schedule gridRef14x300) = true := by decide +kernel

theorem entered : Lift.Entry rule 30290 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,30,32⟩ 176 11 30290
    (Carrier.stop 177 schedule gridRef14x300) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30290 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30290 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 147, 148, 155, 160, 163, 164, 168, 170, 171, 172]

theorem transferred : RawEntry witness split 30290 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30290 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30290 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30290) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30290+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30290) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30290 frame ∧
      Highway (fun i => orbit v (30290+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x300
