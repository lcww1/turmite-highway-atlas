import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x407 155 0xe00000100200000000000100000100200300400500600700000100000000000100200000100000100000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2068
#last_grid gridRef15x407 runRef15x407

namespace Ref15x407
def rule := Lift.literal 154 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 129, 131, 134, 135, 136, 138, 146, 148, 149, 150, 153]
def split : Second.Split 13 := ⟨8,6,12,2,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xe00000100200000000000100000100200300400500600700000100000000000100200000100000100000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 129, 131, 134, 135, 136, 138, 146, 148, 149, 150, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=154) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 129, 131, 134, 135, 136, 138, 146, 148, 149, 150, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 2068 (start 11) gridRef15x407 := runRef15x407

theorem grid : Lift.gate 155 20 11 frame split 24270
    (Carrier.stop 155 schedule gridRef15x407) = true := by decide +kernel

theorem entered : Lift.Entry rule 24270 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,27⟩ 154 11 24270
    (Carrier.stop 155 schedule gridRef15x407) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24270 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24270 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 129, 131, 134, 135, 136, 138, 146, 148, 149, 150, 153]

theorem transferred : RawEntry witness split 24270 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24270 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24270 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=24270) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24270+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=24270) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24270 frame ∧
      Highway (fun i => orbit v (24270+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x407
