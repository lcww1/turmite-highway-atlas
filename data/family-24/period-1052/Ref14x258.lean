import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x258 155 0xd00e00000100000100200000000100000100200300000000000100200300400500000100200300400000100000100200000100000100200300400500000000100200000000100000100200000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 3595
#last_grid gridRef14x258 runRef14x258

namespace Ref14x258
def rule := Lift.literal 154 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 107, 109, 110, 113, 114, 120, 122, 125, 127, 132, 138, 139, 140, 144, 146, 147, 150, 152]
def split : Second.Split 12 := ⟨8,2,1,1,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00e00000100000100200000000100000100200300000000000100200300400500000100200300400000100000100200000100000100200300400500000000100200000000100000100200000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 107, 109, 110, 113, 114, 120, 122, 125, 127, 132, 138, 139, 140, 144, 146, 147, 150, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=154) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 107, 109, 110, 113, 114, 120, 122, 125, 127, 132, 138, 139, 140, 144, 146, 147, 150, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 3595 (start 22) gridRef14x258 := runRef14x258

theorem grid : Lift.gate 155 13 22 frame split 31707
    (Carrier.stop 155 schedule gridRef14x258) = true := by decide +kernel

theorem entered : Lift.Entry rule 31707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-12,31,28⟩ 154 22 31707
    (Carrier.stop 155 schedule gridRef14x258) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31707 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 107, 109, 110, 113, 114, 120, 122, 125, 127, 132, 138, 139, 140, 144, 146, 147, 150, 152]

theorem transferred : RawEntry witness split 31707 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31707 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31707+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31707 frame ∧
      Highway (fun i => orbit v (31707+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x258
