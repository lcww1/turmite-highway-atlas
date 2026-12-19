import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x528 175 0x1000000100200000100200000100200300000100000000000000000000000100000000000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 3160
#last_grid gridRef17x528 runRef17x528

namespace Ref17x528
def rule := Lift.literal 174 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 153, 155, 156, 157, 158, 159, 160, 161, 163, 167, 170, 173]
def split : Second.Split 15 := ⟨10,8,15,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000100200000100200000100200300000100000000000000000000000100000000000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 153, 155, 156, 157, 158, 159, 160, 161, 163, 167, 170, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=174) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 153, 155, 156, 157, 158, 159, 160, 161, 163, 167, 170, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 3160 (start 23) gridRef17x528 := runRef17x528

theorem grid : Lift.gate 175 19 23 frame split 32285
    (Carrier.stop 175 schedule gridRef17x528) = true := by decide +kernel

theorem entered : Lift.Entry rule 32285 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,29,28⟩ 174 23 32285
    (Carrier.stop 175 schedule gridRef17x528) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32285 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32285 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 153, 155, 156, 157, 158, 159, 160, 161, 163, 167, 170, 173]

theorem transferred : RawEntry witness split 32285 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32285 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32285 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=32285) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32285+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=32285) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32285 frame ∧
      Highway (fun i => orbit v (32285+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x528
