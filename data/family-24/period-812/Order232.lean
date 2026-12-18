import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder232 161 0xa00000000100200000000100000000000100000000100200000100000100200300000100000000100200300400500600700000100000100200300000100000100200300400500000000000100000100200000100200000100200300400500600700800900000000000100200000000100000100200000100200000000100200000100000000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 4458
#last_grid gridOrder232 runOrder232

namespace Order232
def rule := Lift.literal 160 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 135, 136, 138, 142, 144, 147, 148, 150, 151, 152, 154, 155, 158, 159]
def split : Second.Split 9 := ⟨4,0,7,2,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00000000100200000000100000000000100000000100200000100000100200300000100000000100200300400500600700000100000100200300000100000100200300400500000000000100000100200000100200000100200300400500600700800900000000000100200000000100000100200000100200000000100200000100000000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 135, 136, 138, 142, 144, 147, 148, 150, 151, 152, 154, 155, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=160) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 135, 136, 138, 142, 144, 147, 148, 150, 151, 152, 154, 155, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 4458 (start 19) gridOrder232 := runOrder232

theorem grid : Lift.gate 161 22 19 frame split 33746
    (Carrier.stop 161 schedule gridOrder232) = true := by decide +kernel

theorem entered : Lift.Entry rule 33746 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,36,32⟩ 160 19 33746
    (Carrier.stop 161 schedule gridOrder232) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33746 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33746 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 135, 136, 138, 142, 144, 147, 148, 150, 151, 152, 154, 155, 158, 159]

theorem transferred : RawEntry witness split 33746 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33746 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33746 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33746) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33746+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33746) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33746 frame ∧
      Highway (fun i => orbit v (33746+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order232
