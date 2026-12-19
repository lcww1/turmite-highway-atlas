import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1065 224 0x1000000100200300400000100000100200000000100000000100000000100200300400000000100200300000100200000100000100200300400500000000100000000100200300000100200000000100000100000100200000100200300000100000000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 11515
#last_grid gridRef17x1065 runRef17x1065

namespace Ref17x1065
def rule := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 165, 168, 170, 172, 173, 176, 180, 181, 183, 184, 190, 192, 195, 199, 200, 205, 206, 208, 209, 211, 212, 215, 217, 222]
def split : Second.Split 15 := ⟨8,3,6,4,10,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000100200300400000100000100200000000100000000100000000100200300400000000100200300000100200000100000100200300400500000000100000000100200300000100200000000100000100000100200000100200300000100000000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 165, 168, 170, 172, 173, 176, 180, 181, 183, 184, 190, 192, 195, 199, 200, 205, 206, 208, 209, 211, 212, 215, 217, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 165, 168, 170, 172, 173, 176, 180, 181, 183, 184, 190, 192, 195, 199, 200, 205, 206, 208, 209, 211, 212, 215, 217, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 11515 (start 24) gridRef17x1065 := runRef17x1065

theorem grid : Lift.gate 224 13 24 frame split 93355
    (Carrier.stop 224 schedule gridRef17x1065) = true := by decide +kernel

theorem entered : Lift.Entry rule 93355 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,42,45⟩ 223 24 93355
    (Carrier.stop 224 schedule gridRef17x1065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93355 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93355 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 165, 168, 170, 172, 173, 176, 180, 181, 183, 184, 190, 192, 195, 199, 200, 205, 206, 208, 209, 211, 212, 215, 217, 222]

theorem transferred : RawEntry witness split 93355 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93355 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93355 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=93355) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93355+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=93355) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93355 frame ∧
      Highway (fun i => orbit v (93355+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1065
