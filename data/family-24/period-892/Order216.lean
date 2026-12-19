import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder216 201 0xb00000000100200300000100200300400000100200300000100000000100200300400000100000100200000100000000100200000000000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 17460
#last_grid gridOrder216 runOrder216

namespace Order216
def rule := Lift.literal 200 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 166, 169, 170, 172, 175, 177, 182, 183, 185, 189, 194, 198, 199]
def split : Second.Split 10 := ⟨5,7,3,2,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-15),.east⟩
def schedule := 0xb00000000100200300000100200300400000100200300000100000000100200300400000100000100200000100000000100200000000000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 166, 169, 170, 172, 175, 177, 182, 183, 185, 189, 194, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=200) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 166, 169, 170, 172, 175, 177, 182, 183, 185, 189, 194, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 17460 (start 23) gridOrder216 := runOrder216

theorem grid : Lift.gate 201 22 23 frame split 102918
    (Carrier.stop 201 schedule gridOrder216) = true := by decide +kernel

theorem entered : Lift.Entry rule 102918 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-25,47,54⟩ 200 23 102918
    (Carrier.stop 201 schedule gridOrder216) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102918 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102918 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 165, 166, 169, 170, 172, 175, 177, 182, 183, 185, 189, 194, 198, 199]

theorem transferred : RawEntry witness split 102918 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102918 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102918 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=102918) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102918+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=102918) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102918 frame ∧
      Highway (fun i => orbit v (102918+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order216
