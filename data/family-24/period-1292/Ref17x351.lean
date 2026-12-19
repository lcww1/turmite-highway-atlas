import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x351 199 0x1001101201300000000000100200300000100200000100000100000000100200000000000000000100000000000000000100200000100000000000100200300000100000100200300000100000100000100000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 5574
#last_grid gridRef17x351 runRef17x351

namespace Ref17x351
def rule := Lift.literal 198 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 160, 161, 162, 164, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 183, 185, 188, 192, 193, 194]
def split : Second.Split 15 := ⟨1,7,15,11,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001101201300000000000100200300000100200000100000100000000100200000000000000000100000000000000000100200000100000000000100200300000100000100200300000100000100000100000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 160, 161, 162, 164, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 183, 185, 188, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=198) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 160, 161, 162, 164, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 183, 185, 188, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 5574 (start 24) gridRef17x351 := runRef17x351

theorem grid : Lift.gate 199 19 24 frame split 46969
    (Carrier.stop 199 schedule gridRef17x351) = true := by decide +kernel

theorem entered : Lift.Entry rule 46969 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-13,33,28⟩ 198 24 46969
    (Carrier.stop 199 schedule gridRef17x351) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46969 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46969 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 160, 161, 162, 164, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 183, 185, 188, 192, 193, 194]

theorem transferred : RawEntry witness split 46969 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46969 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46969 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46969) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46969+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46969) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46969 frame ∧
      Highway (fun i => orbit v (46969+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x351
