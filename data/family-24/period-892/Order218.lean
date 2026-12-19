import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder218 122 0xb00c00d00000000100000100000100200300000100000100200300000000100200000000000100000100200000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1890
#last_grid gridOrder218 runOrder218

namespace Order218
def rule := Lift.literal 121 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 97, 98, 99, 102, 103, 107, 109, 113, 115, 117, 118]
def split : Second.Split 10 := ⟨5,7,1,2,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xb00c00d00000000100000100000100200300000100000100200300000000100200000000000100000100200000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 122 schedule :=
  Lift.checked (k:=121) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 97, 98, 99, 102, 103, 107, 109, 113, 115, 117, 118]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=121) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 97, 98, 99, 102, 103, 107, 109, 113, 115, 117, 118]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 122 schedule 1890 (start 11) gridOrder218 := runOrder218

theorem grid : Lift.gate 122 13 11 frame split 18789
    (Carrier.stop 122 schedule gridOrder218) = true := by decide +kernel

theorem entered : Lift.Entry rule 18789 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,31⟩ 121 11 18789
    (Carrier.stop 122 schedule gridOrder218) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18789 ≤ 121 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18789 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 118 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 97, 98, 99, 102, 103, 107, 109, 113, 115, 117, 118]

theorem transferred : RawEntry witness split 18789 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18789 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18789 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18789) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18789+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18789) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 121 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18789 frame ∧
      Highway (fun i => orbit v (18789+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=121) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order218
