import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x280 140 0xe00000000000000100200300000100200300400000100000000000000000000100200300000100200000000000000000000100000000000000000000000000000100000100200300400500000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 1624
#last_grid gridRef15x280 runRef15x280

namespace Ref15x280
def rule := Lift.literal 139 [13, 28, 43, 58, 73, 87, 88, 89, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 115, 119, 120, 121, 122, 123, 124, 126, 131, 135, 136, 137, 138]
def split : Second.Split 13 := ⟨1,8,0,9,3,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,5),.north⟩
def schedule := 0xe00000000000000100200300000100200300400000100000000000000000000100200300000100200000000000000000000100000000000000000000000000000100000100200300400500000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 115, 119, 120, 121, 122, 123, 124, 126, 131, 135, 136, 137, 138]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=139) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 115, 119, 120, 121, 122, 123, 124, 126, 131, 135, 136, 137, 138]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 1624 (start 12) gridRef15x280 := runRef15x280

theorem grid : Lift.gate 140 13 12 frame split 19923
    (Carrier.stop 140 schedule gridRef15x280) = true := by decide +kernel

theorem entered : Lift.Entry rule 19923 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-17,28,24⟩ 139 12 19923
    (Carrier.stop 140 schedule gridRef15x280) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19923 ≤ 139 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19923 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 138 [13, 28, 43, 58, 73, 87, 88, 89, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 115, 119, 120, 121, 122, 123, 124, 126, 131, 135, 136, 137, 138]

theorem transferred : RawEntry witness split 19923 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19923 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19923 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=19923) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19923+i)) 1132 (2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=19923) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 139 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19923 frame ∧
      Highway (fun i => orbit v (19923+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=139) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x280
