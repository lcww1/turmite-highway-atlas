import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder344 195 0xb00c00d00000000100000000000000100200000000100200000100200000000100200300000000100200300000000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 15666
#last_grid gridOrder344 runOrder344

namespace Order344
def rule := Lift.literal 194 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 169, 170, 174, 175, 178, 181, 182, 185, 186, 187, 188, 190, 191]
def split : Second.Split 10 := ⟨3,4,3,4,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00c00d00000000100000000000000100200000000100200000100200000000100200300000000100200300000000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 169, 170, 174, 175, 178, 181, 182, 185, 186, 187, 188, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=194) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 169, 170, 174, 175, 178, 181, 182, 185, 186, 187, 188, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 15666 (start 24) gridOrder344 := runOrder344

theorem grid : Lift.gate 195 20 24 frame split 100870
    (Carrier.stop 195 schedule gridOrder344) = true := by decide +kernel

theorem entered : Lift.Entry rule 100870 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-25,48,51⟩ 194 24 100870
    (Carrier.stop 195 schedule gridOrder344) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100870 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100870 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 169, 170, 174, 175, 178, 181, 182, 185, 186, 187, 188, 190, 191]

theorem transferred : RawEntry witness split 100870 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100870 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100870 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=100870) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100870+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=100870) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100870 frame ∧
      Highway (fun i => orbit v (100870+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order344
