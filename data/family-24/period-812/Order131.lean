import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder131 153 0xa00b00c00d00e00000000100200000100200300000000000100000000000000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900000100000000000100000100200300400000100200000000100200300400500000000000000100000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 3364
#last_grid gridOrder131 runOrder131

namespace Order131
def rule := Lift.literal 152 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 131, 132, 133, 134, 135, 137, 138, 139, 143, 146, 147]
def split : Second.Split 9 := ⟨1,5,1,5,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xa00b00c00d00e00000000100200000100200300000000000100000000000000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900000100000000000100000100200300400000100200000000100200300400500000000000000100000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 131, 132, 133, 134, 135, 137, 138, 139, 143, 146, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=152) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 131, 132, 133, 134, 135, 137, 138, 139, 143, 146, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 3364 (start 11) gridOrder131 := runOrder131

theorem grid : Lift.gate 153 16 11 frame split 26502
    (Carrier.stop 153 schedule gridOrder131) = true := by decide +kernel

theorem entered : Lift.Entry rule 26502 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,31,28⟩ 152 11 26502
    (Carrier.stop 153 schedule gridOrder131) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26502 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26502 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 78, 79, 82, 87, 89, 90, 91, 93, 103, 114, 127, 131, 132, 133, 134, 135, 137, 138, 139, 143, 146, 147]

theorem transferred : RawEntry witness split 26502 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26502 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26502 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26502) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26502+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26502) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26502 frame ∧
      Highway (fun i => orbit v (26502+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order131
