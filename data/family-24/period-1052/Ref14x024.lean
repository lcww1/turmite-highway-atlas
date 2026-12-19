import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x024 207 0xd00000100000000100000100000100200300000000000100200300000100000100000000100200000100200000100200300000100000100200300400000000000000000000000100200000000100000100200300000100000000000000100200300000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000000000100200000100000000100200000000000000000000000000000000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 11242
#last_grid gridRef14x024 runRef14x024

namespace Ref14x024
def rule := Lift.literal 206 [12, 26, 40, 54, 68, 81, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 102, 105, 106, 107, 110, 111, 123, 136, 139, 140, 141, 145, 146, 147, 148, 150, 154, 156, 157, 160, 161, 162, 163, 164, 165, 166, 171, 173, 177, 180, 183, 184, 186, 188, 192, 193, 194, 198, 200, 202, 203, 205]
def split : Second.Split 12 := ⟨9,9,1,0,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,15),.north⟩
def schedule := 0xd00000100000000100000100000100200300000000000100200300000100000100000000100200000100200000100200300000100000100200300400000000000000000000000100200000000100000100200300000100000000000000100200300000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000000000100200000100000000100200000000000000000000000000000000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 102, 105, 106, 107, 110, 111, 123, 136, 139, 140, 141, 145, 146, 147, 148, 150, 154, 156, 157, 160, 161, 162, 163, 164, 165, 166, 171, 173, 177, 180, 183, 184, 186, 188, 192, 193, 194, 198, 200, 202, 203, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 102, 105, 106, 107, 110, 111, 123, 136, 139, 140, 141, 145, 146, 147, 148, 150, 154, 156, 157, 160, 161, 162, 163, 164, 165, 166, 171, 173, 177, 180, 183, 184, 186, 188, 192, 193, 194, 198, 200, 202, 203, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 11242 (start 25) gridRef14x024 := runRef14x024

theorem grid : Lift.gate 207 19 25 frame split 84355
    (Carrier.stop 207 schedule gridRef14x024) = true := by decide +kernel

theorem entered : Lift.Entry rule 84355 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-17,50,40⟩ 206 25 84355
    (Carrier.stop 207 schedule gridRef14x024) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84355 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84355 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 102, 105, 106, 107, 110, 111, 123, 136, 139, 140, 141, 145, 146, 147, 148, 150, 154, 156, 157, 160, 161, 162, 163, 164, 165, 166, 171, 173, 177, 180, 183, 184, 186, 188, 192, 193, 194, 198, 200, 202, 203, 205]

theorem transferred : RawEntry witness split 84355 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84355 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84355 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=84355) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84355+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=84355) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84355 frame ∧
      Highway (fun i => orbit v (84355+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x024
