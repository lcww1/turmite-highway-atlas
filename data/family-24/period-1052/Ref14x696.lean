import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x696 169 0xd00000000100000100000000000000100000000100000100000100200000000100000100000100200300400000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2505
#last_grid gridRef14x696 runRef14x696

namespace Ref14x696
def rule := Lift.literal 168 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 144, 146, 148, 149, 152, 154, 156, 157, 159, 160, 161, 162, 164, 166, 167]
def split : Second.Split 12 := ⟨4,9,7,5,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000000100000100000000000000100000000100000100000100200000000100000100000100200300400000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 144, 146, 148, 149, 152, 154, 156, 157, 159, 160, 161, 162, 164, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=168) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 144, 146, 148, 149, 152, 154, 156, 157, 159, 160, 161, 162, 164, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 2505 (start 11) gridRef14x696 := runRef14x696

theorem grid : Lift.gate 169 13 11 frame split 21191
    (Carrier.stop 169 schedule gridRef14x696) = true := by decide +kernel

theorem entered : Lift.Entry rule 21191 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,22,24⟩ 168 11 21191
    (Carrier.stop 169 schedule gridRef14x696) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21191 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21191 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 144, 146, 148, 149, 152, 154, 156, 157, 159, 160, 161, 162, 164, 166, 167]

theorem transferred : RawEntry witness split 21191 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21191 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21191 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21191) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21191+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21191) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21191 frame ∧
      Highway (fun i => orbit v (21191+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x696
