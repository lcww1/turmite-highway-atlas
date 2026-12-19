import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder277 172 0xb00c00000100200300000000100000100000000100200300400500600700000000000100200300000100000100000100200000000000000000000000000100000000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100000100000100200300400000000100200300000000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 5427
#last_grid gridOrder277 runOrder277

namespace Order277
def rule := Lift.literal 171 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 151, 159, 160, 162, 164, 165, 169]
def split : Second.Split 10 := ⟨2,7,2,5,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xb00c00000100200300000000100000100000000100200300400500600700000000000100200300000100000100000100200000000000000000000000000100000000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100000100000100200300400000000100200300000000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 151, 159, 160, 162, 164, 165, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=171) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 151, 159, 160, 162, 164, 165, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 5427 (start 17) gridOrder277 := runOrder277

theorem grid : Lift.gate 172 22 17 frame split 39815
    (Carrier.stop 172 schedule gridOrder277) = true := by decide +kernel

theorem entered : Lift.Entry rule 39815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,32,36⟩ 171 17 39815
    (Carrier.stop 172 schedule gridOrder277) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39815 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39815 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 151, 159, 160, 162, 164, 165, 169]

theorem transferred : RawEntry witness split 39815 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39815 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39815 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39815) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39815+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39815) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39815 frame ∧
      Highway (fun i => orbit v (39815+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order277
