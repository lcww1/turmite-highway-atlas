import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x547 187 0xd00000100000000100000100200300000000100200300400000100000100200300000000100200300400000100200300000100200000000100200000100200000100200300000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 3148
#last_grid gridRef14x547 runRef14x547

namespace Ref14x547
def rule := Lift.literal 186 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 180, 182, 183, 185]
def split : Second.Split 12 := ⟨3,9,1,6,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000100000000100000100200300000000100200300400000100000100200300000000100200300400000100200300000100200000000100200000100200000100200300000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 180, 182, 183, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=186) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 180, 182, 183, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3148 (start 15) gridRef14x547 := runRef14x547

theorem grid : Lift.gate 187 20 15 frame split 33254
    (Carrier.stop 187 schedule gridRef14x547) = true := by decide +kernel

theorem entered : Lift.Entry rule 33254 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,32,31⟩ 186 15 33254
    (Carrier.stop 187 schedule gridRef14x547) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33254 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33254 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 180, 182, 183, 185]

theorem transferred : RawEntry witness split 33254 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33254 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33254 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33254) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33254+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33254) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33254 frame ∧
      Highway (fun i => orbit v (33254+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x547
