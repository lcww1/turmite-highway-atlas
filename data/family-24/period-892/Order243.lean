import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder243 133 0xb00000100200000000100000100200000100000000000100000000000100000000100000100200300400500600700800900000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2310
#last_grid gridOrder243 runOrder243

namespace Order243
def rule := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 114, 115, 116, 118, 119, 120, 122, 125, 127, 128, 131]
def split : Second.Split 10 := ⟨5,4,9,2,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xb00000100200000000100000100200000100000000000100000000000100000000100000100200300400500600700800900000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 114, 115, 116, 118, 119, 120, 122, 125, 127, 128, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 114, 115, 116, 118, 119, 120, 122, 125, 127, 128, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 2310 (start 12) gridOrder243 := runOrder243

theorem grid : Lift.gate 133 20 12 frame split 22230
    (Carrier.stop 133 schedule gridOrder243) = true := by decide +kernel

theorem entered : Lift.Entry rule 22230 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,31,26⟩ 132 12 22230
    (Carrier.stop 133 schedule gridOrder243) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22230 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22230 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 114, 115, 116, 118, 119, 120, 122, 125, 127, 128, 131]

theorem transferred : RawEntry witness split 22230 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22230 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22230 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22230) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22230+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22230) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22230 frame ∧
      Highway (fun i => orbit v (22230+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order243
