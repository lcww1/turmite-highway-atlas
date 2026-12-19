import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder228 190 0xb00c00d00000000000000000100000100200000000100000000000000000100000100200300000100000000100000000100000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 9171
#last_grid gridOrder228 runOrder228

namespace Order228
def rule := Lift.literal 189 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 156, 158, 159, 161, 162, 164, 168, 170, 171, 172, 173, 174, 176, 177, 180, 182, 183, 184, 185, 186]
def split : Second.Split 10 := ⟨2,2,8,5,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,10),.north⟩
def schedule := 0xb00c00d00000000000000000100000100200000000100000000000000000100000100200300000100000000100000000100000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 156, 158, 159, 161, 162, 164, 168, 170, 171, 172, 173, 174, 176, 177, 180, 182, 183, 184, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 156, 158, 159, 161, 162, 164, 168, 170, 171, 172, 173, 174, 176, 177, 180, 182, 183, 184, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 9171 (start 18) gridOrder228 := runOrder228

theorem grid : Lift.gate 190 17 18 frame split 63569
    (Carrier.stop 190 schedule gridOrder228) = true := by decide +kernel

theorem entered : Lift.Entry rule 63569 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-25,36,41⟩ 189 18 63569
    (Carrier.stop 190 schedule gridOrder228) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63569 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63569 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 156, 158, 159, 161, 162, 164, 168, 170, 171, 172, 173, 174, 176, 177, 180, 182, 183, 184, 185, 186]

theorem transferred : RawEntry witness split 63569 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63569 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63569 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63569) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63569+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63569) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63569 frame ∧
      Highway (fun i => orbit v (63569+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order228
