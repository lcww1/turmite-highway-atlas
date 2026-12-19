import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x800 238 0xe00f00000100000000000100000100000000100000100000100000000100200000100200300000100200000100000000000100000000000000000000000000100000100000100200000000000100000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10287
#last_grid gridRef15x800 runRef15x800

namespace Ref15x800
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 196, 197, 198, 199, 200, 201, 202, 203, 205, 206, 207, 209, 212, 216, 219, 220, 222, 224, 226, 227, 229, 231, 232, 233, 235]
def split : Second.Split 13 := ⟨4,9,2,6,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f00000100000000000100000100000000100000100000100000000100200000100200300000100200000100000000000100000000000000000000000000100000100000100200000000000100000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 196, 197, 198, 199, 200, 201, 202, 203, 205, 206, 207, 209, 212, 216, 219, 220, 222, 224, 226, 227, 229, 231, 232, 233, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 196, 197, 198, 199, 200, 201, 202, 203, 205, 206, 207, 209, 212, 216, 219, 220, 222, 224, 226, 227, 229, 231, 232, 233, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 10287 (start 17) gridRef15x800 := runRef15x800

theorem grid : Lift.gate 238 19 17 frame split 75511
    (Carrier.stop 238 schedule gridRef15x800) = true := by decide +kernel

theorem entered : Lift.Entry rule 75511 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,34,44⟩ 237 17 75511
    (Carrier.stop 238 schedule gridRef15x800) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75511 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75511 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 196, 197, 198, 199, 200, 201, 202, 203, 205, 206, 207, 209, 212, 216, 219, 220, 222, 224, 226, 227, 229, 231, 232, 233, 235]

theorem transferred : RawEntry witness split 75511 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75511 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75511 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75511) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75511+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75511) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75511 frame ∧
      Highway (fun i => orbit v (75511+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x800
