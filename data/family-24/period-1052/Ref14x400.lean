import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x400 139 0xd00000100000000100200000100200000100000100200000000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 2223
#last_grid gridRef14x400 runRef14x400

namespace Ref14x400
def rule := Lift.literal 138 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 123, 126, 128, 131, 134, 135, 137]
def split : Second.Split 12 := ⟨7,2,2,2,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00000100000000100200000100200000100000100200000000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 123, 126, 128, 131, 134, 135, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=138) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 123, 126, 128, 131, 134, 135, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 2223 (start 14) gridRef14x400 := runRef14x400

theorem grid : Lift.gate 139 13 14 frame split 20627
    (Carrier.stop 139 schedule gridRef14x400) = true := by decide +kernel

theorem entered : Lift.Entry rule 20627 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,22,29⟩ 138 14 20627
    (Carrier.stop 139 schedule gridRef14x400) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20627 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20627 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 123, 126, 128, 131, 134, 135, 137]

theorem transferred : RawEntry witness split 20627 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20627 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20627 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20627) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20627+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20627) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20627 frame ∧
      Highway (fun i => orbit v (20627+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x400
