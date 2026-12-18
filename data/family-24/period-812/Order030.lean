import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder030 131 0xa00b00000000100200000000000100000000100200300000000000100000000100200300400500600000100200300400500600700800900a00b00000100200300000000100000100000000000000100200300400500600000000000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 2915
#last_grid gridOrder030 runOrder030

namespace Order030
def rule := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 72, 79, 80, 81, 82, 84, 86, 87, 91, 103, 110, 111, 113, 114, 115, 119, 120, 122, 123, 124, 127, 128]
def split : Second.Split 9 := ⟨6,4,9,0,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00b00000000100200000000000100000000100200300000000000100000000100200300400500600000100200300400500600700800900a00b00000100200300000000100000100000000000000100200300400500600000000000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 72, 79, 80, 81, 82, 84, 86, 87, 91, 103, 110, 111, 113, 114, 115, 119, 120, 122, 123, 124, 127, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=130) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 72, 79, 80, 81, 82, 84, 86, 87, 91, 103, 110, 111, 113, 114, 115, 119, 120, 122, 123, 124, 127, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 2915 (start 16) gridOrder030 := runOrder030

theorem grid : Lift.gate 131 24 16 frame split 26176
    (Carrier.stop 131 schedule gridOrder030) = true := by decide +kernel

theorem entered : Lift.Entry rule 26176 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,32,32⟩ 130 16 26176
    (Carrier.stop 131 schedule gridOrder030) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26176 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26176 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 72, 79, 80, 81, 82, 84, 86, 87, 91, 103, 110, 111, 113, 114, 115, 119, 120, 122, 123, 124, 127, 128]

theorem transferred : RawEntry witness split 26176 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26176 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26176 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26176) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26176+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26176) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26176 frame ∧
      Highway (fun i => orbit v (26176+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order030
