import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x959 220 0x1000000100000100200000000000100200000100200300000100000000100000000000000100000000000000000100000000100000100200000000100000100000000100200000000100200300400500600700800900000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 6898
#last_grid gridRef17x959 runRef17x959

namespace Ref17x959
def rule := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 179, 181, 182, 185, 187, 188, 190, 191, 192, 193, 194, 196, 197, 198, 199, 201, 202, 204, 208, 211, 212, 213, 216, 218]
def split : Second.Split 15 := ⟨4,3,15,8,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000100000100200000000000100200000100200300000100000000100000000000000100000000000000000100000000100000100200000000100000100000000100200000000100200300400500600700800900000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 179, 181, 182, 185, 187, 188, 190, 191, 192, 193, 194, 196, 197, 198, 199, 201, 202, 204, 208, 211, 212, 213, 216, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 179, 181, 182, 185, 187, 188, 190, 191, 192, 193, 194, 196, 197, 198, 199, 201, 202, 204, 208, 211, 212, 213, 216, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 6898 (start 25) gridRef17x959 := runRef17x959

theorem grid : Lift.gate 220 23 25 frame split 65077
    (Carrier.stop 220 schedule gridRef17x959) = true := by decide +kernel

theorem entered : Lift.Entry rule 65077 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-17,41,37⟩ 219 25 65077
    (Carrier.stop 220 schedule gridRef17x959) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65077 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65077 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 179, 181, 182, 185, 187, 188, 190, 191, 192, 193, 194, 196, 197, 198, 199, 201, 202, 204, 208, 211, 212, 213, 216, 218]

theorem transferred : RawEntry witness split 65077 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65077 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65077 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=65077) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65077+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=65077) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65077 frame ∧
      Highway (fun i => orbit v (65077+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x959
