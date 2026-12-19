import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x635 246 0xe00f01001100000100200000100200000100000100200000000100200300000000000000100000100000000100000000000100000100200000100000100000100200300400500000100200300400500000000100200300400500600700000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7679
#last_grid gridRef15x635 runRef15x635

namespace Ref15x635
def rule := Lift.literal 245 [13, 28, 43, 58, 73, 87, 88, 91, 94, 95, 97, 99, 100, 101, 108, 109, 110, 112, 114, 116, 119, 122, 123, 124, 125, 128, 132, 137, 138, 139, 140, 145, 146, 147, 148, 149, 150, 152, 158, 163, 165, 170, 171, 173, 175, 176, 178, 180, 183, 191, 192, 198, 204, 206, 208, 211, 213, 214, 215, 217, 218, 220, 222, 223, 224, 225, 229, 230, 233, 235, 238, 241]
def split : Second.Split 13 := ⟨3,9,5,7,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,17),.west⟩
def schedule := 0xe00f01001100000100200000100200000100000100200000000100200300000000000000100000100000000100000000000100000100200000100000100000100200300400500000100200300400500000000100200300400500600700000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 94, 95, 97, 99, 100, 101, 108, 109, 110, 112, 114, 116, 119, 122, 123, 124, 125, 128, 132, 137, 138, 139, 140, 145, 146, 147, 148, 149, 150, 152, 158, 163, 165, 170, 171, 173, 175, 176, 178, 180, 183, 191, 192, 198, 204, 206, 208, 211, 213, 214, 215, 217, 218, 220, 222, 223, 224, 225, 229, 230, 233, 235, 238, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=245) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 94, 95, 97, 99, 100, 101, 108, 109, 110, 112, 114, 116, 119, 122, 123, 124, 125, 128, 132, 137, 138, 139, 140, 145, 146, 147, 148, 149, 150, 152, 158, 163, 165, 170, 171, 173, 175, 176, 178, 180, 183, 191, 192, 198, 204, 206, 208, 211, 213, 214, 215, 217, 218, 220, 222, 223, 224, 225, 229, 230, 233, 235, 238, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 7679 (start 17) gridRef15x635 := runRef15x635

theorem grid : Lift.gate 246 15 17 frame split 60286
    (Carrier.stop 246 schedule gridRef15x635) = true := by decide +kernel

theorem entered : Lift.Entry rule 60286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-24,33,45⟩ 245 17 60286
    (Carrier.stop 246 schedule gridRef15x635) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60286 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 91, 94, 95, 97, 99, 100, 101, 108, 109, 110, 112, 114, 116, 119, 122, 123, 124, 125, 128, 132, 137, 138, 139, 140, 145, 146, 147, 148, 149, 150, 152, 158, 163, 165, 170, 171, 173, 175, 176, 178, 180, 183, 191, 192, 198, 204, 206, 208, 211, 213, 214, 215, 217, 218, 220, 222, 223, 224, 225, 229, 230, 233, 235, 238, 241]

theorem transferred : RawEntry witness split 60286 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60286 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60286+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60286 frame ∧
      Highway (fun i => orbit v (60286+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x635
