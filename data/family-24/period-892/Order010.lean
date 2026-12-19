import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder010 157 0xb00000100200300000000000000000000100200000000000100000100000100200000000100000000100000100000100200300000000000000000100200300000100000000000100200300400500600700800900a00000100200000100000000000000100200300400000100200300000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2469
#last_grid gridOrder010 runOrder010

namespace Order010
def rule := Lift.literal 156 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 111, 112, 114, 118, 119, 120, 121, 122, 126, 128, 130, 131, 133, 134, 137, 139, 141, 142, 143, 146, 147, 148, 149, 150, 151, 155]
def split : Second.Split 10 := ⟨0,0,10,7,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000100200300000000000000000000100200000000000100000100000100200000000100000000100000100000100200300000000000000000100200300000100000000000100200300400500600700800900a00000100200000100000000000000100200300400000100200300000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 111, 112, 114, 118, 119, 120, 121, 122, 126, 128, 130, 131, 133, 134, 137, 139, 141, 142, 143, 146, 147, 148, 149, 150, 151, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 111, 112, 114, 118, 119, 120, 121, 122, 126, 128, 130, 131, 133, 134, 137, 139, 141, 142, 143, 146, 147, 148, 149, 150, 151, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 2469 (start 11) gridOrder010 := runOrder010

theorem grid : Lift.gate 157 13 11 frame split 24771
    (Carrier.stop 157 schedule gridOrder010) = true := by decide +kernel

theorem entered : Lift.Entry rule 24771 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,32,29⟩ 156 11 24771
    (Carrier.stop 157 schedule gridOrder010) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24771 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24771 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 111, 112, 114, 118, 119, 120, 121, 122, 126, 128, 130, 131, 133, 134, 137, 139, 141, 142, 143, 146, 147, 148, 149, 150, 151, 155]

theorem transferred : RawEntry witness split 24771 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24771 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24771 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24771) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24771+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24771) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24771 frame ∧
      Highway (fun i => orbit v (24771+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order010
