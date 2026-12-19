import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x275 180 0xd00e00000100200000000000100000000100200000100200000100000100200000000000100200000000100000100200300400500600700000000100000000000000100200300400000100200000000100200300400500600000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 3932
#last_grid gridRef14x275 runRef14x275

namespace Ref14x275
def rule := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 150, 152, 153, 156, 157, 158, 161, 163, 166, 169, 170, 172, 173, 174, 177]
def split : Second.Split 12 := ⟨8,0,10,1,10,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00e00000100200000000000100000000100200000100200000100000100200000000000100200000000100000100200300400500600700000000100000000000000100200300400000100200000000100200300400500600000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 150, 152, 153, 156, 157, 158, 161, 163, 166, 169, 170, 172, 173, 174, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 150, 152, 153, 156, 157, 158, 161, 163, 166, 169, 170, 172, 173, 174, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 3932 (start 15) gridRef14x275 := runRef14x275

theorem grid : Lift.gate 180 13 15 frame split 31177
    (Carrier.stop 180 schedule gridRef14x275) = true := by decide +kernel

theorem entered : Lift.Entry rule 31177 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,27,36⟩ 179 15 31177
    (Carrier.stop 180 schedule gridRef14x275) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31177 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31177 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 127, 128, 131, 136, 137, 138, 139, 141, 142, 150, 152, 153, 156, 157, 158, 161, 163, 166, 169, 170, 172, 173, 174, 177]

theorem transferred : RawEntry witness split 31177 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31177 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31177 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31177) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31177+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31177) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31177 frame ∧
      Highway (fun i => orbit v (31177+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x275
