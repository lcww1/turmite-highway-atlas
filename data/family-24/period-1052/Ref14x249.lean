import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x249 170 0xd00000000100000100200000100200000000000100200300000000000000000100200300400500600000000100000000000000100200300400000100200000000100200300400500600000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 3542
#last_grid gridRef14x249 runRef14x249

namespace Ref14x249
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 149, 150, 151, 152, 153, 157, 158, 159, 162, 165, 167, 168]
def split : Second.Split 12 := ⟨8,2,10,1,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00000000100000100200000100200000000000100200300000000000000000100200300400500600000000100000000000000100200300400000100200000000100200300400500600000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 149, 150, 151, 152, 153, 157, 158, 159, 162, 165, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 149, 150, 151, 152, 153, 157, 158, 159, 162, 165, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3542 (start 19) gridRef14x249 := runRef14x249

theorem grid : Lift.gate 170 13 19 frame split 30289
    (Carrier.stop 170 schedule gridRef14x249) = true := by decide +kernel

theorem entered : Lift.Entry rule 30289 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,31,30⟩ 169 19 30289
    (Carrier.stop 170 schedule gridRef14x249) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30289 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30289 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 149, 150, 151, 152, 153, 157, 158, 159, 162, 165, 167, 168]

theorem transferred : RawEntry witness split 30289 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30289 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30289 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30289) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30289+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30289) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30289 frame ∧
      Highway (fun i => orbit v (30289+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x249
