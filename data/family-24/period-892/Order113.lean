import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder113 196 0xb00000000000000100000100200300000100000000000000000100200300400000000000100200000100000100000000100200000100200000100000000000000100200000100000100200000000100200300400000100000100000100000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 14800
#last_grid gridOrder113 runOrder113

namespace Order113
def rule := Lift.literal 195 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 165, 167, 169, 172, 173, 174, 179, 180, 181, 182, 183, 185, 189, 191, 192, 193, 194]
def split : Second.Split 10 := ⟨1,1,3,6,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-15),.east⟩
def schedule := 0xb00000000000000100000100200300000100000000000000000100200300400000000000100200000100000100000000100200000100200000100000000000000100200000100000100200000000100200300400000100000100000100000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 165, 167, 169, 172, 173, 174, 179, 180, 181, 182, 183, 185, 189, 191, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=195) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 165, 167, 169, 172, 173, 174, 179, 180, 181, 182, 183, 185, 189, 191, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 14800 (start 21) gridOrder113 := runOrder113

theorem grid : Lift.gate 196 21 21 frame split 98094
    (Carrier.stop 196 schedule gridOrder113) = true := by decide +kernel

theorem entered : Lift.Entry rule 98094 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-24,51,48⟩ 195 21 98094
    (Carrier.stop 196 schedule gridOrder113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98094 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98094 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 165, 167, 169, 172, 173, 174, 179, 180, 181, 182, 183, 185, 189, 191, 192, 193, 194]

theorem transferred : RawEntry witness split 98094 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98094 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98094 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=98094) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98094+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=98094) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98094 frame ∧
      Highway (fun i => orbit v (98094+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order113
