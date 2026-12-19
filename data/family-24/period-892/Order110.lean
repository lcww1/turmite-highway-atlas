import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder110 126 0xb00000000000000100200300400500600000000100200000000100200300400500600700800900a00000000100200300000100000100000000000100000100000000100000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2882
#last_grid gridOrder110 runOrder110

namespace Order110
def rule := Lift.literal 125 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 110, 113, 114, 121, 122, 123, 124]
def split : Second.Split 10 := ⟨1,1,0,6,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xb00000000000000100200300400500600000000100200000000100200300400500600700800900a00000000100200300000100000100000000000100000100000000100000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 110, 113, 114, 121, 122, 123, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=125) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 110, 113, 114, 121, 122, 123, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 2882 (start 11) gridOrder110 := runOrder110

theorem grid : Lift.gate 126 13 11 frame split 25029
    (Carrier.stop 126 schedule gridOrder110) = true := by decide +kernel

theorem entered : Lift.Entry rule 25029 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,28,30⟩ 125 11 25029
    (Carrier.stop 126 schedule gridOrder110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25029 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25029 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 110, 113, 114, 121, 122, 123, 124]

theorem transferred : RawEntry witness split 25029 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25029 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25029 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25029) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25029+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25029) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25029 frame ∧
      Highway (fun i => orbit v (25029+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order110
