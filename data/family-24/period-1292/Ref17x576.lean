import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x576 190 0x1000000100200300400500600700000100200300000000100000000000000000000100000100000100200000100000100000100000100200000100000100000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 3884
#last_grid gridRef17x576 runRef17x576

namespace Ref17x576
def rule := Lift.literal 189 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 150, 152, 155, 157, 159, 161, 164, 166, 168, 169, 170, 171, 172, 173, 175, 176, 180, 188]
def split : Second.Split 15 := ⟨10,5,15,2,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000100200300400500600700000100200300000000100000000000000000000100000100000100200000100000100000100000100200000100000100000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 150, 152, 155, 157, 159, 161, 164, 166, 168, 169, 170, 171, 172, 173, 175, 176, 180, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=189) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 150, 152, 155, 157, 159, 161, 164, 166, 168, 169, 170, 171, 172, 173, 175, 176, 180, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 3884 (start 23) gridRef17x576 := runRef17x576

theorem grid : Lift.gate 190 19 23 frame split 38481
    (Carrier.stop 190 schedule gridRef17x576) = true := by decide +kernel

theorem entered : Lift.Entry rule 38481 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,33,28⟩ 189 23 38481
    (Carrier.stop 190 schedule gridRef17x576) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38481 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38481 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 150, 152, 155, 157, 159, 161, 164, 166, 168, 169, 170, 171, 172, 173, 175, 176, 180, 188]

theorem transferred : RawEntry witness split 38481 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38481 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38481 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=38481) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38481+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=38481) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38481 frame ∧
      Highway (fun i => orbit v (38481+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x576
