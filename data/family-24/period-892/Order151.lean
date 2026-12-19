import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder151 179 0xb00c00d00e00f00000000000000100000000100200000000100000000100200300400500000000000100000100200000000000000000000100000000000100200300400500000000100200300000100000100000100000000000000100200300000000000100200000100000100000000100000100200000100000000100000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 7537
#last_grid gridOrder151 runOrder151

namespace Order151
def rule := Lift.literal 178 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 152, 153, 154, 160, 161, 163, 164, 167, 168, 170, 171, 172, 173]
def split : Second.Split 10 := ⟨6,4,2,1,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xb00c00d00e00f00000000000000100000000100200000000100000000100200300400500000000000100000100200000000000000000000100000000000100200300400500000000100200300000100000100000100000000000000100200300000000000100200000100000100000000100000100200000100000000100000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 152, 153, 154, 160, 161, 163, 164, 167, 168, 170, 171, 172, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=178) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 152, 153, 154, 160, 161, 163, 164, 167, 168, 170, 171, 172, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 7537 (start 17) gridOrder151 := runOrder151

theorem grid : Lift.gate 179 19 17 frame split 57891
    (Carrier.stop 179 schedule gridOrder151) = true := by decide +kernel

theorem entered : Lift.Entry rule 57891 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,50,38⟩ 178 17 57891
    (Carrier.stop 179 schedule gridOrder151) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57891 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57891 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 152, 153, 154, 160, 161, 163, 164, 167, 168, 170, 171, 172, 173]

theorem transferred : RawEntry witness split 57891 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57891 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57891 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=57891) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57891+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=57891) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57891 frame ∧
      Highway (fun i => orbit v (57891+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order151
