import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x440 238 0xe00000100000000000100200300000100000100200000000100000000000100000000000000000100200300000000100000000000000000100200000100200300000000100000000100000000100000000100000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 10109
#last_grid gridRef15x440 runRef15x440

namespace Ref15x440
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 198, 201, 202, 203, 204, 205, 207, 208, 212, 213, 214, 215, 216, 218, 219, 220, 222, 223, 226, 228, 232, 233, 234, 236]
def split : Second.Split 13 := ⟨2,7,6,8,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000000000100200300000100000100200000000100000000000100000000000000000100200300000000100000000000000000100200000100200300000000100000000100000000100000000100000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 198, 201, 202, 203, 204, 205, 207, 208, 212, 213, 214, 215, 216, 218, 219, 220, 222, 223, 226, 228, 232, 233, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 198, 201, 202, 203, 204, 205, 207, 208, 212, 213, 214, 215, 216, 218, 219, 220, 222, 223, 226, 228, 232, 233, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 10109 (start 23) gridRef15x440 := runRef15x440

theorem grid : Lift.gate 238 13 23 frame split 65439
    (Carrier.stop 238 schedule gridRef15x440) = true := by decide +kernel

theorem entered : Lift.Entry rule 65439 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,37,36⟩ 237 23 65439
    (Carrier.stop 238 schedule gridRef15x440) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65439 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65439 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 184, 185, 187, 188, 190, 191, 193, 194, 198, 201, 202, 203, 204, 205, 207, 208, 212, 213, 214, 215, 216, 218, 219, 220, 222, 223, 226, 228, 232, 233, 234, 236]

theorem transferred : RawEntry witness split 65439 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65439 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65439 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65439) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65439+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65439) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65439 frame ∧
      Highway (fun i => orbit v (65439+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x440
