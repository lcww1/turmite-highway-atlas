import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder287 143 0xb00c00d00e00f01001101200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300000100000100000100000000000100000000100200300000000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 5115
#last_grid gridOrder287 runOrder287

namespace Order287
def rule := Lift.literal 142 [10, 22, 34, 46, 58, 71, 73, 74, 75, 77, 78, 82, 83, 85, 86, 87, 89, 91, 93, 97, 110, 122, 134]
def split : Second.Split 10 := ⟨2,8,1,5,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-22),.east⟩
def schedule := 0xb00c00d00e00f01001101200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300000100000100000100000000000100000000100200300000000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[10, 22, 34, 46, 58, 71, 73, 74, 75, 77, 78, 82, 83, 85, 86, 87, 89, 91, 93, 97, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=142) (rs:=[10, 22, 34, 46, 58, 71, 73, 74, 75, 77, 78, 82, 83, 85, 86, 87, 89, 91, 93, 97, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 5115 (start 16) gridOrder287 := runOrder287

theorem grid : Lift.gate 143 15 16 frame split 51156
    (Carrier.stop 143 schedule gridOrder287) = true := by decide +kernel

theorem entered : Lift.Entry rule 51156 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-25,34,48⟩ 142 16 51156
    (Carrier.stop 143 schedule gridOrder287) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51156 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51156 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 71, 73, 74, 75, 77, 78, 82, 83, 85, 86, 87, 89, 91, 93, 97]

theorem transferred : RawEntry witness split 51156 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51156 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51156 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51156) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51156+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51156) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51156 frame ∧
      Highway (fun i => orbit v (51156+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order287
