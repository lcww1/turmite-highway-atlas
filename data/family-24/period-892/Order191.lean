import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder191 178 0xb00000000100000000000000100200300400000100200000000000100200300400000100000000000100200300000000000000000000000000000000100200300400500000100200300000100000000100200000100000000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 12094
#last_grid gridOrder191 runOrder191

namespace Order191
def rule := Lift.literal 177 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 128, 132, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 151, 152, 153, 155, 160, 161, 162, 165, 170, 171, 172, 173, 175, 176]
def split : Second.Split 10 := ⟨6,0,6,1,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-20),.south⟩
def schedule := 0xb00000000100000000000000100200300400000100200000000000100200300400000100000000000100200300000000000000000000000000000000100200300400500000100200300000100000000100200000100000000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 128, 132, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 151, 152, 153, 155, 160, 161, 162, 165, 170, 171, 172, 173, 175, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=177) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 128, 132, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 151, 152, 153, 155, 160, 161, 162, 165, 170, 171, 172, 173, 175, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 12094 (start 21) gridOrder191 := runOrder191

theorem grid : Lift.gate 178 17 21 frame split 77625
    (Carrier.stop 178 schedule gridOrder191) = true := by decide +kernel

theorem entered : Lift.Entry rule 77625 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-25,41,47⟩ 177 21 77625
    (Carrier.stop 178 schedule gridOrder191) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77625 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77625 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 128, 132, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 151, 152, 153, 155, 160, 161, 162, 165, 170, 171, 172, 173, 175, 176]

theorem transferred : RawEntry witness split 77625 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77625 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77625 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=77625) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77625+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=77625) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77625 frame ∧
      Highway (fun i => orbit v (77625+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order191
