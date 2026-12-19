import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x410 180 0xd00000100000000100000000000000100000100000000100200000000000100000100200000000000100200000000100200300000100000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 3706
#last_grid gridRef14x410 runRef14x410

namespace Ref14x410
def rule := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 149, 150, 153, 154, 155, 158, 160, 161, 162, 165, 166, 168, 170, 171, 172, 173, 175, 176, 178]
def split : Second.Split 12 := ⟨7,1,5,2,9,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00000100000000100000000000000100000100000000100200000000000100000100200000000000100200000000100200300000100000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 149, 150, 153, 154, 155, 158, 160, 161, 162, 165, 166, 168, 170, 171, 172, 173, 175, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 149, 150, 153, 154, 155, 158, 160, 161, 162, 165, 166, 168, 170, 171, 172, 173, 175, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 3706 (start 16) gridRef14x410 := runRef14x410

theorem grid : Lift.gate 180 13 16 frame split 31149
    (Carrier.stop 180 schedule gridRef14x410) = true := by decide +kernel

theorem entered : Lift.Entry rule 31149 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,26,31⟩ 179 16 31149
    (Carrier.stop 180 schedule gridRef14x410) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31149 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31149 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 149, 150, 153, 154, 155, 158, 160, 161, 162, 165, 166, 168, 170, 171, 172, 173, 175, 176, 178]

theorem transferred : RawEntry witness split 31149 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31149 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31149 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31149) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31149+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31149) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31149 frame ∧
      Highway (fun i => orbit v (31149+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x410
