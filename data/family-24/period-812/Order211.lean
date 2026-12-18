import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder211 152 0xa00000100200000000000000100000100200300400500000000100000000000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100000000000100000100000100000000000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 4252
#last_grid gridOrder211 runOrder211

namespace Order211
def rule := Lift.literal 151 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 133, 135, 136, 142, 144, 145, 146, 147, 150]
def split : Second.Split 9 := ⟨2,5,1,4,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xa00000100200000000000000100000100200300400500000000100000000000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100000000000100000100000100000000000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 133, 135, 136, 142, 144, 145, 146, 147, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=151) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 133, 135, 136, 142, 144, 145, 146, 147, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4252 (start 19) gridOrder211 := runOrder211

theorem grid : Lift.gate 152 20 19 frame split 32890
    (Carrier.stop 152 schedule gridOrder211) = true := by decide +kernel

theorem entered : Lift.Entry rule 32890 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,38,32⟩ 151 19 32890
    (Carrier.stop 152 schedule gridOrder211) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32890 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32890 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 133, 135, 136, 142, 144, 145, 146, 147, 150]

theorem transferred : RawEntry witness split 32890 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32890 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32890 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32890) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32890+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32890) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32890 frame ∧
      Highway (fun i => orbit v (32890+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order211
