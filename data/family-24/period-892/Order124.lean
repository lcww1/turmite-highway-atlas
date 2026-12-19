import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder124 190 0xb00000000000100200000000100000100200300400500600000000000100000000100200000000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 12932
#last_grid gridOrder124 runOrder124

namespace Order124
def rule := Lift.literal 189 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 168, 169, 171, 172, 173, 180, 182, 183, 186, 187, 188]
def split : Second.Split 10 := ⟨1,2,3,6,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-15),.east⟩
def schedule := 0xb00000000000100200000000100000100200300400500600000000000100000000100200000000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 168, 169, 171, 172, 173, 180, 182, 183, 186, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 168, 169, 171, 172, 173, 180, 182, 183, 186, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 12932 (start 19) gridOrder124 := runOrder124

theorem grid : Lift.gate 190 24 19 frame split 91214
    (Carrier.stop 190 schedule gridOrder124) = true := by decide +kernel

theorem entered : Lift.Entry rule 91214 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-27,43,56⟩ 189 19 91214
    (Carrier.stop 190 schedule gridOrder124) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91214 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91214 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 168, 169, 171, 172, 173, 180, 182, 183, 186, 187, 188]

theorem transferred : RawEntry witness split 91214 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91214 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91214 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=91214) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91214+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=91214) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91214 frame ∧
      Highway (fun i => orbit v (91214+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order124
