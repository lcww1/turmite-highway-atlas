import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder147 196 0xb00c00000000100000100200000000000000100000000000100000000100000000000100200300000100200000000100000000100000000100000000100200000100000000000000000000100200300400500600700800900000000000100000000100200300400500000000100200300400500000100000100200000000100000100000000100000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 7589
#last_grid gridOrder147 runOrder147

namespace Order147
def rule := Lift.literal 195 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 107, 108, 110, 112, 113, 116, 118, 124, 125, 131, 132, 134, 135, 136, 146, 147, 148, 149, 150, 151, 153, 156, 157, 159, 160, 162, 163, 165, 166, 169, 173, 174, 175, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 192, 193]
def split : Second.Split 10 := ⟨1,4,4,6,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xb00c00000000100000100200000000000000100000000000100000000100000000000100200300000100200000000100000000100000000100000000100200000100000000000000000000100200300400500600700800900000000000100000000100200300400500000000100200300400500000100000100200000000100000100000000100000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 107, 108, 110, 112, 113, 116, 118, 124, 125, 131, 132, 134, 135, 136, 146, 147, 148, 149, 150, 151, 153, 156, 157, 159, 160, 162, 163, 165, 166, 169, 173, 174, 175, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=195) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 107, 108, 110, 112, 113, 116, 118, 124, 125, 131, 132, 134, 135, 136, 146, 147, 148, 149, 150, 151, 153, 156, 157, 159, 160, 162, 163, 165, 166, 169, 173, 174, 175, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 7589 (start 24) gridOrder147 := runOrder147

theorem grid : Lift.gate 196 17 24 frame split 53011
    (Carrier.stop 196 schedule gridOrder147) = true := by decide +kernel

theorem entered : Lift.Entry rule 53011 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,47,39⟩ 195 24 53011
    (Carrier.stop 196 schedule gridOrder147) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53011 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53011 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 107, 108, 110, 112, 113, 116, 118, 124, 125, 131, 132, 134, 135, 136, 146, 147, 148, 149, 150, 151, 153, 156, 157, 159, 160, 162, 163, 165, 166, 169, 173, 174, 175, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 192, 193]

theorem transferred : RawEntry witness split 53011 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53011 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53011 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53011) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53011+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53011) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53011 frame ∧
      Highway (fun i => orbit v (53011+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order147
