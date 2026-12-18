import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder241 151 0xa00000100000000000100000100200000000100200000000000100000000100000000000000100000000100000100000000100000100200300000100200300400500600700800000100200300400500600700800900a00000000100200300000100200300000000100000100000000000100200000000100000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 2896
#last_grid gridOrder241 runOrder241

namespace Order241
def rule := Lift.literal 150 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 112, 116, 118, 119, 121, 123, 124, 126, 127, 128, 129, 131, 132, 134, 135, 136, 139, 140, 143, 145, 146, 147, 149]
def split : Second.Split 9 := ⟨3,0,1,3,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00000100000000000100000100200000000100200000000000100000000100000000000000100000000100000100000000100000100200300000100200300400500600700800000100200300400500600700800900a00000000100200300000100200300000000100000100000000000100200000000100000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 112, 116, 118, 119, 121, 123, 124, 126, 127, 128, 129, 131, 132, 134, 135, 136, 139, 140, 143, 145, 146, 147, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=150) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 112, 116, 118, 119, 121, 123, 124, 126, 127, 128, 129, 131, 132, 134, 135, 136, 139, 140, 143, 145, 146, 147, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2896 (start 11) gridOrder241 := runOrder241

theorem grid : Lift.gate 151 20 11 frame split 23830
    (Carrier.stop 151 schedule gridOrder241) = true := by decide +kernel

theorem entered : Lift.Entry rule 23830 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,28,32⟩ 150 11 23830
    (Carrier.stop 151 schedule gridOrder241) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23830 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23830 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 112, 116, 118, 119, 121, 123, 124, 126, 127, 128, 129, 131, 132, 134, 135, 136, 139, 140, 143, 145, 146, 147, 149]

theorem transferred : RawEntry witness split 23830 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23830 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23830 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23830) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23830+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23830) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23830 frame ∧
      Highway (fun i => orbit v (23830+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order241
