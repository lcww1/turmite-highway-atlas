import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1008 220 0x1001101201301401501600000100000000100200300400000100200300000000000000100200300000000100000100200000100000000100000000100200000100000100000000000000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 7374
#last_grid gridRef17x1008 runRef17x1008

namespace Ref17x1008
def rule := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 176, 178, 181, 182, 184, 185, 187, 190, 192, 193, 197, 198, 199, 200, 204, 209, 210, 212]
def split : Second.Split 15 := ⟨8,6,15,4,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-8),.south⟩
def schedule := 0x1001101201301401501600000100000000100200300400000100200300000000000000100200300000000100000100200000100000000100000000100200000100000100000000000000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 176, 178, 181, 182, 184, 185, 187, 190, 192, 193, 197, 198, 199, 200, 204, 209, 210, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 176, 178, 181, 182, 184, 185, 187, 190, 192, 193, 197, 198, 199, 200, 204, 209, 210, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 7374 (start 24) gridRef17x1008 := runRef17x1008

theorem grid : Lift.gate 220 24 24 frame split 61609
    (Carrier.stop 220 schedule gridRef17x1008) = true := by decide +kernel

theorem entered : Lift.Entry rule 61609 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-20,38,34⟩ 219 24 61609
    (Carrier.stop 220 schedule gridRef17x1008) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61609 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61609 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 176, 178, 181, 182, 184, 185, 187, 190, 192, 193, 197, 198, 199, 200, 204, 209, 210, 212]

theorem transferred : RawEntry witness split 61609 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61609 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61609 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61609) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61609+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61609) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61609 frame ∧
      Highway (fun i => orbit v (61609+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1008
