import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x481 224 0xd00000100200300400000000000000100200000100000100000100000100200300000000100000100200300000000100200300400500000000100000100200300000000100200300000000000100200000100200300000000100200300000000100200000100000000100200300400000100000100000000000000000000100200300400500000000100000000100200000000100000000100200300400000000000000100000100000000000000000100000000000000000100000100200000000000100000100200300000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 16589
#last_grid gridRef14x481 runRef14x481

namespace Ref14x481
def rule := Lift.literal 223 [12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173, 174, 175, 179, 180, 184, 186, 187, 193, 194, 198, 200, 201, 205, 207, 209, 211, 214, 215, 216, 217, 222]
def split : Second.Split 12 := ⟨6,6,12,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,22),.north⟩
def schedule := 0xd00000100200300400000000000000100200000100000100000100000100200300000000100000100200300000000100200300400500000000100000100200300000000100200300000000000100200000100200300000000100200300000000100200000100000000100200300400000100000100000000000000000000100200300400500000000100000000100200000000100000000100200300400000000000000100000100000000000000000100000000000000000100000100200000000000100000100200300000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173, 174, 175, 179, 180, 184, 186, 187, 193, 194, 198, 200, 201, 205, 207, 209, 211, 214, 215, 216, 217, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=223) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173, 174, 175, 179, 180, 184, 186, 187, 193, 194, 198, 200, 201, 205, 207, 209, 211, 214, 215, 216, 217, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 16589 (start 22) gridRef14x481 := runRef14x481

theorem grid : Lift.gate 224 15 22 frame split 100813
    (Carrier.stop 224 schedule gridRef14x481) = true := by decide +kernel

theorem entered : Lift.Entry rule 100813 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,44,48⟩ 223 22 100813
    (Carrier.stop 224 schedule gridRef14x481) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100813 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100813 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173, 174, 175, 179, 180, 184, 186, 187, 193, 194, 198, 200, 201, 205, 207, 209, 211, 214, 215, 216, 217, 222]

theorem transferred : RawEntry witness split 100813 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100813 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100813 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=100813) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100813+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=100813) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100813 frame ∧
      Highway (fun i => orbit v (100813+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x481
