import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x085 182 0xd00000000100200300000000000100200300400500000000000100200000100000100200300000100000000000100000100000100000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 3090
#last_grid gridRef14x085 runRef14x085

namespace Ref14x085
def rule := Lift.literal 181 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 166, 167, 173, 174, 175, 179, 180]
def split : Second.Split 12 := ⟨9,4,5,0,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00000000100200300000000000100200300400500000000000100200000100000100200300000100000000000100000100000100000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 166, 167, 173, 174, 175, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=181) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 166, 167, 173, 174, 175, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 3090 (start 12) gridRef14x085 := runRef14x085

theorem grid : Lift.gate 182 14 12 frame split 25149
    (Carrier.stop 182 schedule gridRef14x085) = true := by decide +kernel

theorem entered : Lift.Entry rule 25149 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,26,26⟩ 181 12 25149
    (Carrier.stop 182 schedule gridRef14x085) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25149 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25149 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 166, 167, 173, 174, 175, 179, 180]

theorem transferred : RawEntry witness split 25149 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25149 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25149 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25149) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25149+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25149) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25149 frame ∧
      Highway (fun i => orbit v (25149+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x085
