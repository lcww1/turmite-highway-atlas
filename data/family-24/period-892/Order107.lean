import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder107 158 0xb00c00d00000000000100000100200000000000100000000100000000000000000100200000000000100000000100000100200000100200000100200300000000000000000000000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 7761
#last_grid gridOrder107 runOrder107

namespace Order107
def rule := Lift.literal 157 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 115, 116, 120, 123, 126, 128, 129, 131, 132, 133, 136, 137, 138, 139, 140, 142, 143, 145, 146, 147, 150, 152, 153, 154]
def split : Second.Split 10 := ⟨1,0,8,6,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xb00c00d00000000000100000100200000000000100000000100000000000000000100200000000000100000000100000100200000100200000100200300000000000000000000000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 115, 116, 120, 123, 126, 128, 129, 131, 132, 133, 136, 137, 138, 139, 140, 142, 143, 145, 146, 147, 150, 152, 153, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 115, 116, 120, 123, 126, 128, 129, 131, 132, 133, 136, 137, 138, 139, 140, 142, 143, 145, 146, 147, 150, 152, 153, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 7761 (start 22) gridOrder107 := runOrder107

theorem grid : Lift.gate 158 18 22 frame split 62868
    (Carrier.stop 158 schedule gridOrder107) = true := by decide +kernel

theorem entered : Lift.Entry rule 62868 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,44,43⟩ 157 22 62868
    (Carrier.stop 158 schedule gridOrder107) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62868 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62868 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 115, 116, 120, 123, 126, 128, 129, 131, 132, 133, 136, 137, 138, 139, 140, 142, 143, 145, 146, 147, 150, 152, 153, 154]

theorem transferred : RawEntry witness split 62868 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62868 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62868 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62868) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62868+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62868) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62868 frame ∧
      Highway (fun i => orbit v (62868+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order107
