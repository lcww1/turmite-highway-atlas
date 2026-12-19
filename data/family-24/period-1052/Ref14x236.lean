import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x236 174 0xd00000000000000100000100000000000100000100000000100000000100000000100200300400500600700800900000000100000000000000100200300400000100200000000100200300400500600000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 3040
#last_grid gridRef14x236 runRef14x236

namespace Ref14x236
def rule := Lift.literal 173 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 152, 153, 155, 156, 158, 159, 161, 163, 164, 165, 167, 169, 170, 171, 172]
def split : Second.Split 12 := ⟨8,3,10,1,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00000000000000100000100000000000100000100000000100000000100000000100200300400500600700800900000000100000000000000100200300400000100200000000100200300400500600000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 152, 153, 155, 156, 158, 159, 161, 163, 164, 165, 167, 169, 170, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=173) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 152, 153, 155, 156, 158, 159, 161, 163, 164, 165, 167, 169, 170, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 3040 (start 14) gridRef14x236 := runRef14x236

theorem grid : Lift.gate 174 13 14 frame split 24917
    (Carrier.stop 174 schedule gridRef14x236) = true := by decide +kernel

theorem entered : Lift.Entry rule 24917 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,22,30⟩ 173 14 24917
    (Carrier.stop 174 schedule gridRef14x236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24917 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24917 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 152, 153, 155, 156, 158, 159, 161, 163, 164, 165, 167, 169, 170, 171, 172]

theorem transferred : RawEntry witness split 24917 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24917 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24917 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=24917) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24917+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=24917) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24917 frame ∧
      Highway (fun i => orbit v (24917+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x236
