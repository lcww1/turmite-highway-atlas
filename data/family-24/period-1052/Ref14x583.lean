import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x583 174 0xd00000000000100200000000000000000000000100200300400500600700800000100000100000000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 4560
#last_grid gridRef14x583 runRef14x583

namespace Ref14x583
def rule := Lift.literal 173 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 152, 161, 162, 163, 164, 165, 166, 167, 170, 171, 172]
def split : Second.Split 12 := ⟨5,10,1,4,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000000100200000000000000000000000100200300400500600700800000100000100000000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 152, 161, 162, 163, 164, 165, 166, 167, 170, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=173) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 152, 161, 162, 163, 164, 165, 166, 167, 170, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 4560 (start 16) gridRef14x583 := runRef14x583

theorem grid : Lift.gate 174 21 16 frame split 46970
    (Carrier.stop 174 schedule gridRef14x583) = true := by decide +kernel

theorem entered : Lift.Entry rule 46970 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,33,39⟩ 173 16 46970
    (Carrier.stop 174 schedule gridRef14x583) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46970 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46970 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 152, 161, 162, 163, 164, 165, 166, 167, 170, 171, 172]

theorem transferred : RawEntry witness split 46970 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46970 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46970 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=46970) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46970+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=46970) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46970 frame ∧
      Highway (fun i => orbit v (46970+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x583
