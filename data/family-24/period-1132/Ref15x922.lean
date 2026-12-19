import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x922 219 0xe00000100000000000000000000100000100000000000100200000000100200000100200000000100200300400000000100000100000000100200300000000000000000000000000000000000000000000100000000100200000100000100000000000000000100200000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 13074
#last_grid gridRef15x922 runRef15x922

namespace Ref15x922
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 151, 152, 153, 154, 155, 157, 159, 162, 163, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 182, 183, 185, 187, 188, 193, 194, 197, 200, 201, 204, 205, 206, 208, 210, 211, 212, 213, 214, 215, 217]
def split : Second.Split 13 := ⟨5,5,12,5,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-3),.east⟩
def schedule := 0xe00000100000000000000000000100000100000000000100200000000100200000100200000000100200300400000000100000100000000100200300000000000000000000000000000000000000000000100000000100200000100000100000000000000000100200000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 151, 152, 153, 154, 155, 157, 159, 162, 163, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 182, 183, 185, 187, 188, 193, 194, 197, 200, 201, 204, 205, 206, 208, 210, 211, 212, 213, 214, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 151, 152, 153, 154, 155, 157, 159, 162, 163, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 182, 183, 185, 187, 188, 193, 194, 197, 200, 201, 204, 205, 206, 208, 210, 211, 212, 213, 214, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 13074 (start 19) gridRef15x922 := runRef15x922

theorem grid : Lift.gate 219 36 19 frame split 95850
    (Carrier.stop 219 schedule gridRef15x922) = true := by decide +kernel

theorem entered : Lift.Entry rule 95850 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-27,42,51⟩ 218 19 95850
    (Carrier.stop 219 schedule gridRef15x922) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95850 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95850 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 151, 152, 153, 154, 155, 157, 159, 162, 163, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 182, 183, 185, 187, 188, 193, 194, 197, 200, 201, 204, 205, 206, 208, 210, 211, 212, 213, 214, 215, 217]

theorem transferred : RawEntry witness split 95850 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95850 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95850 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95850) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95850+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95850) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95850 frame ∧
      Highway (fun i => orbit v (95850+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x922
