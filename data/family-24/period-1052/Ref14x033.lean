import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x033 178 0xd00000100200000000000100200000100000100000100000100000100000000000000100000000000100200000000100200000000100200300000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 4344
#last_grid gridRef14x033 runRef14x033

namespace Ref14x033
def rule := Lift.literal 177 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 151, 152, 153, 155, 156, 157, 158, 160, 162, 164, 166, 168, 171, 172, 173, 176]
def split : Second.Split 12 := ⟨9,8,5,0,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000100200000000000100200000100000100000100000100000100000000000000100000000000100200000000100200000000100200300000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 151, 152, 153, 155, 156, 157, 158, 160, 162, 164, 166, 168, 171, 172, 173, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=177) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 151, 152, 153, 155, 156, 157, 158, 160, 162, 164, 166, 168, 171, 172, 173, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4344 (start 12) gridRef14x033 := runRef14x033

theorem grid : Lift.gate 178 13 12 frame split 34085
    (Carrier.stop 178 schedule gridRef14x033) = true := by decide +kernel

theorem entered : Lift.Entry rule 34085 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,28,34⟩ 177 12 34085
    (Carrier.stop 178 schedule gridRef14x033) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34085 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34085 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 151, 152, 153, 155, 156, 157, 158, 160, 162, 164, 166, 168, 171, 172, 173, 176]

theorem transferred : RawEntry witness split 34085 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34085 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34085 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34085) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34085+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34085) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34085 frame ∧
      Highway (fun i => orbit v (34085+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x033
