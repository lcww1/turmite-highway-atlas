import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x162 245 0xf00000100200300400000000100200000000000000100000100000000000100000100000100000100000000100000000000100000000100000000100000000000100200300000100200300000100200300400500600000100000100000100200300000100000000100000000100200300000100200000100200000000000000000000100000000000100200300400000100200300000100000100000100200000100200300400500600700000000100000000100000000100000000000100200300400000000000000000000100000100200000000000100200000000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 14552
#last_grid gridRef16x162 runRef16x162

namespace Ref16x162
def rule := Lift.literal 244 [14, 30, 46, 62, 78, 94, 96, 98, 99, 102, 103, 104, 107, 109, 110, 111, 112, 113, 114, 119, 120, 121, 123, 124, 126, 127, 129, 130, 138, 141, 143, 145, 149, 154, 155, 156, 158, 159, 160, 161, 162, 163, 166, 169, 173, 174, 176, 177, 179, 183, 185, 187, 194, 198, 202, 203, 204, 206, 207, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 226, 227, 229, 231, 232, 233, 234, 237, 238, 243]
def split : Second.Split 14 := ⟨0,10,12,11,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-18),.south⟩
def schedule := 0xf00000100200300400000000100200000000000000100000100000000000100000100000100000100000000100000000000100000000100000000100000000000100200300000100200300000100200300400500600000100000100000100200300000100000000100000000100200300000100200000100200000000000000000000100000000000100200300400000100200300000100000100000100200000100200300400500600700000000100000000100000000100000000000100200300400000000000000000000100000100200000000000100200000000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[14, 30, 46, 62, 78, 94, 96, 98, 99, 102, 103, 104, 107, 109, 110, 111, 112, 113, 114, 119, 120, 121, 123, 124, 126, 127, 129, 130, 138, 141, 143, 145, 149, 154, 155, 156, 158, 159, 160, 161, 162, 163, 166, 169, 173, 174, 176, 177, 179, 183, 185, 187, 194, 198, 202, 203, 204, 206, 207, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 226, 227, 229, 231, 232, 233, 234, 237, 238, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=244) (rs:=[14, 30, 46, 62, 78, 94, 96, 98, 99, 102, 103, 104, 107, 109, 110, 111, 112, 113, 114, 119, 120, 121, 123, 124, 126, 127, 129, 130, 138, 141, 143, 145, 149, 154, 155, 156, 158, 159, 160, 161, 162, 163, 166, 169, 173, 174, 176, 177, 179, 183, 185, 187, 194, 198, 202, 203, 204, 206, 207, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 226, 227, 229, 231, 232, 233, 234, 237, 238, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 14552 (start 26) gridRef16x162 := runRef16x162

theorem grid : Lift.gate 245 13 26 frame split 104777
    (Carrier.stop 245 schedule gridRef16x162) = true := by decide +kernel

theorem entered : Lift.Entry rule 104777 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-19,50,41⟩ 244 26 104777
    (Carrier.stop 245 schedule gridRef16x162) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104777 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104777 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [14, 30, 46, 62, 78, 94, 96, 98, 99, 102, 103, 104, 107, 109, 110, 111, 112, 113, 114, 119, 120, 121, 123, 124, 126, 127, 129, 130, 138, 141, 143, 145, 149, 154, 155, 156, 158, 159, 160, 161, 162, 163, 166, 169, 173, 174, 176, 177, 179, 183, 185, 187, 194, 198, 202, 203, 204, 206, 207, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 226, 227, 229, 231, 232, 233, 234, 237, 238, 243]

theorem transferred : RawEntry witness split 104777 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104777 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104777 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104777) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104777+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104777) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104777 frame ∧
      Highway (fun i => orbit v (104777+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x162
