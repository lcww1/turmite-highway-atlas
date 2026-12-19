import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder291 190 0xb00c00000100200300000100200000100000100000100000100000000000000000000100000100200300400000000100000100200000000100000000100200300400500000100000000000000000100000100000100200000000000100000000100000100000100000100200300400500000000100000000000100000000000100000000000000100000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 10874
#last_grid gridOrder291 runOrder291

namespace Order291
def rule := Lift.literal 189 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114, 120, 122, 124, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 150, 151, 153, 154, 157, 159, 160, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180, 183, 187]
def split : Second.Split 10 := ⟨2,8,5,5,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00c00000100200300000100200000100000100000100000100000000000000000000100000100200300400000000100000100200000000100000000100200300400500000100000000000000000100000100000100200000000000100000000100000100000100000100200300400500000000100000000000100000000000100000000000000100000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114, 120, 122, 124, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 150, 151, 153, 154, 157, 159, 160, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180, 183, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114, 120, 122, 124, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 150, 151, 153, 154, 157, 159, 160, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180, 183, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 10874 (start 22) gridOrder291 := runOrder291

theorem grid : Lift.gate 190 15 22 frame split 67552
    (Carrier.stop 190 schedule gridOrder291) = true := by decide +kernel

theorem entered : Lift.Entry rule 67552 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-29,38,47⟩ 189 22 67552
    (Carrier.stop 190 schedule gridOrder291) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67552 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67552 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114, 120, 122, 124, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 150, 151, 153, 154, 157, 159, 160, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180, 183, 187]

theorem transferred : RawEntry witness split 67552 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67552 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67552 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67552) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67552+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67552) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67552 frame ∧
      Highway (fun i => orbit v (67552+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order291
