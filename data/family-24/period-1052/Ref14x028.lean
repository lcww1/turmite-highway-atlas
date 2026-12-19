import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x028 147 0xd00e00f01001101201300000000100000000000000100000000000000100000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 2623
#last_grid gridRef14x028 runRef14x028

namespace Ref14x028
def rule := Lift.literal 146 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 128, 129, 130, 131, 133, 134, 135, 136, 138, 139]
def split : Second.Split 12 := ⟨0,2,2,9,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00e00f01001101201300000000100000000000000100000000000000100000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 128, 129, 130, 131, 133, 134, 135, 136, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=146) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 128, 129, 130, 131, 133, 134, 135, 136, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 2623 (start 19) gridRef14x028 := runRef14x028

theorem grid : Lift.gate 147 13 19 frame split 23383
    (Carrier.stop 147 schedule gridRef14x028) = true := by decide +kernel

theorem entered : Lift.Entry rule 23383 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,27,29⟩ 146 19 23383
    (Carrier.stop 147 schedule gridRef14x028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23383 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23383 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 128, 129, 130, 131, 133, 134, 135, 136, 138, 139]

theorem transferred : RawEntry witness split 23383 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23383 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23383 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23383) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23383+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23383) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23383 frame ∧
      Highway (fun i => orbit v (23383+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x028
