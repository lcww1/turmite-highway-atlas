import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x153 240 0xe00000100000000000100200000100200300400000100200000000100200300000100200300000000000000100200000000100200000100200300000000100000000000000000000100200300000100200000100000000100200000100000100200300400000000100200300000000100200300400500600700800900000100000000100200300400000100000000100000000000100200300400500000100000000100000100200000100200300400500000100200300000000000000000000100200000100200000000000000000100000000100000100200300000000100200300000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 7439
#last_grid gridRef15x153 runRef15x153

namespace Ref15x153
def rule := Lift.literal 239 [13, 28, 43, 58, 73, 88, 92, 93, 97, 99, 100, 102, 103, 104, 105, 106, 109, 112, 113, 114, 115, 116, 117, 121, 127, 130, 132, 133, 135, 141, 142, 143, 145, 146, 148, 153, 154, 156, 166, 167, 171, 172, 177, 179, 182, 183, 185, 188, 192, 193, 194, 195, 196, 197, 199, 200, 204, 207, 208, 211, 212, 213, 214, 218, 222, 223, 226, 231, 234, 235, 236, 238]
def split : Second.Split 13 := ⟨0,10,13,10,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-9),.south⟩
def schedule := 0xe00000100000000000100200000100200300400000100200000000100200300000100200300000000000000100200000000100200000100200300000000100000000000000000000100200300000100200000100000000100200000100000100200300400000000100200300000000100200300400500600700800900000100000000100200300400000100000000100000000000100200300400500000100000000100000100200000100200300400500000100200300000000000000000000100200000100200000000000000000100000000100000100200300000000100200300000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[13, 28, 43, 58, 73, 88, 92, 93, 97, 99, 100, 102, 103, 104, 105, 106, 109, 112, 113, 114, 115, 116, 117, 121, 127, 130, 132, 133, 135, 141, 142, 143, 145, 146, 148, 153, 154, 156, 166, 167, 171, 172, 177, 179, 182, 183, 185, 188, 192, 193, 194, 195, 196, 197, 199, 200, 204, 207, 208, 211, 212, 213, 214, 218, 222, 223, 226, 231, 234, 235, 236, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=239) (rs:=[13, 28, 43, 58, 73, 88, 92, 93, 97, 99, 100, 102, 103, 104, 105, 106, 109, 112, 113, 114, 115, 116, 117, 121, 127, 130, 132, 133, 135, 141, 142, 143, 145, 146, 148, 153, 154, 156, 166, 167, 171, 172, 177, 179, 182, 183, 185, 188, 192, 193, 194, 195, 196, 197, 199, 200, 204, 207, 208, 211, 212, 213, 214, 218, 222, 223, 226, 231, 234, 235, 236, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 7439 (start 26) gridRef15x153 := runRef15x153

theorem grid : Lift.gate 240 15 26 frame split 57103
    (Carrier.stop 240 schedule gridRef15x153) = true := by decide +kernel

theorem entered : Lift.Entry rule 57103 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-12,36,32⟩ 239 26 57103
    (Carrier.stop 240 schedule gridRef15x153) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57103 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57103 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [13, 28, 43, 58, 73, 88, 92, 93, 97, 99, 100, 102, 103, 104, 105, 106, 109, 112, 113, 114, 115, 116, 117, 121, 127, 130, 132, 133, 135, 141, 142, 143, 145, 146, 148, 153, 154, 156, 166, 167, 171, 172, 177, 179, 182, 183, 185, 188, 192, 193, 194, 195, 196, 197, 199, 200, 204, 207, 208, 211, 212, 213, 214, 218, 222, 223, 226, 231, 234, 235, 236, 238]

theorem transferred : RawEntry witness split 57103 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57103 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57103 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57103) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57103+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57103) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57103 frame ∧
      Highway (fun i => orbit v (57103+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x153
