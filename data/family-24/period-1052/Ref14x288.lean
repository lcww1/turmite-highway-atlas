import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x288 129 0xd00e00f00000100200000100000000100000000000000100000100200000000100200300400000100200300000100000100200000000100200300400500600000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 2081
#last_grid gridRef14x288 runRef14x288

namespace Ref14x288
def rule := Lift.literal 128 [12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125]
def split : Second.Split 12 := ⟨2,0,2,7,10,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00e00f00000100200000100000000100000000000000100000100200000000100200300400000100200300000100000100200000000100200300400500600000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=128) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 2081 (start 14) gridRef14x288 := runRef14x288

theorem grid : Lift.gate 129 13 14 frame split 26915
    (Carrier.stop 129 schedule gridRef14x288) = true := by decide +kernel

theorem entered : Lift.Entry rule 26915 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,26,31⟩ 128 14 26915
    (Carrier.stop 129 schedule gridRef14x288) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26915 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26915 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [12, 26, 40, 54, 68, 82, 83, 84, 86, 93, 94, 97, 99, 103, 108, 109, 112, 114, 115, 116, 117, 119, 120, 122, 125]

theorem transferred : RawEntry witness split 26915 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26915 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26915 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=26915) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26915+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=26915) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26915 frame ∧
      Highway (fun i => orbit v (26915+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x288
