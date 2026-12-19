import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder168 134 0xb00c00d00000000100000100200300400000100000100200000000000000100200000000000000000000100000100000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 5631
#last_grid gridOrder168 runOrder168

namespace Order168
def rule := Lift.literal 133 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 120, 122, 127, 129, 130]
def split : Second.Split 10 := ⟨6,2,7,1,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-10),.east⟩
def schedule := 0xb00c00d00000000100000100200300400000100000100200000000000000100200000000000000000000100000100000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 120, 122, 127, 129, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=133) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 120, 122, 127, 129, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 5631 (start 17) gridOrder168 := runOrder168

theorem grid : Lift.gate 134 17 17 frame split 42608
    (Carrier.stop 134 schedule gridOrder168) = true := by decide +kernel

theorem entered : Lift.Entry rule 42608 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,38,32⟩ 133 17 42608
    (Carrier.stop 134 schedule gridOrder168) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42608 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42608 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 120, 122, 127, 129, 130]

theorem transferred : RawEntry witness split 42608 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42608 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42608 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42608) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42608+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42608) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42608 frame ∧
      Highway (fun i => orbit v (42608+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order168
