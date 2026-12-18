import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder035 149 0xa00b00000100200000100200000000100000100200000000100000100000000000100200300000100000100200000100200300000100200300000100200300400500600000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 4809
#last_grid gridOrder035 runOrder035

namespace Order035
def rule := Lift.literal 148 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 127, 128, 129, 131, 133, 134, 137, 139, 140, 143, 146]
def split : Second.Split 9 := ⟨6,4,4,0,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00000100200000100200000000100000100200000000100000100000000000100200300000100000100200000100200300000100200300000100200300400500600000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 127, 128, 129, 131, 133, 134, 137, 139, 140, 143, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=148) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 127, 128, 129, 131, 133, 134, 137, 139, 140, 143, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 4809 (start 25) gridOrder035 := runOrder035

theorem grid : Lift.gate 149 13 25 frame split 38075
    (Carrier.stop 149 schedule gridOrder035) = true := by decide +kernel

theorem entered : Lift.Entry rule 38075 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,37,36⟩ 148 25 38075
    (Carrier.stop 149 schedule gridOrder035) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38075 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38075 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 127, 128, 129, 131, 133, 134, 137, 139, 140, 143, 146]

theorem transferred : RawEntry witness split 38075 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38075 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38075 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=38075) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38075+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=38075) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38075 frame ∧
      Highway (fun i => orbit v (38075+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order035
