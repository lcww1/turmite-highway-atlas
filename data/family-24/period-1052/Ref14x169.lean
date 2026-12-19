import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x169 142 0xd00000100200300000100200300000000100200300000100200000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 1989
#last_grid gridRef14x169 runRef14x169

namespace Ref14x169
def rule := Lift.literal 141 [12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 127, 131, 132, 136, 140]
def split : Second.Split 12 := ⟨1,2,0,8,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00000100200300000100200300000000100200300000100200000100000000000000100000000100200300400000000000000100200300000000100000000000000000100200000100000100000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 127, 131, 132, 136, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=141) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 127, 131, 132, 136, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 1989 (start 14) gridRef14x169 := runRef14x169

theorem grid : Lift.gate 142 13 14 frame split 21867
    (Carrier.stop 142 schedule gridRef14x169) = true := by decide +kernel

theorem entered : Lift.Entry rule 21867 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,27,26⟩ 141 14 21867
    (Carrier.stop 142 schedule gridRef14x169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21867 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21867 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [12, 26, 40, 54, 68, 81, 82, 86, 87, 90, 92, 94, 97, 98, 99, 100, 101, 103, 104, 108, 109, 110, 111, 116, 117, 119, 120, 121, 122, 124, 127, 131, 132, 136, 140]

theorem transferred : RawEntry witness split 21867 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21867 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21867 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21867) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21867+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21867) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21867 frame ∧
      Highway (fun i => orbit v (21867+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x169
