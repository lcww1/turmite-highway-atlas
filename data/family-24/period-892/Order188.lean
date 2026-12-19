import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder188 167 0xb00c00000000000100200000100200300400500600000000000100200000000100000000100200300000100200000000100200300400500600700000100000100000100000100000000100200300400500600700000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 6836
#last_grid gridOrder188 runOrder188

namespace Order188
def rule := Lift.literal 166 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 146, 147, 150, 151, 152, 159, 162, 163, 164]
def split : Second.Split 10 := ⟨1,8,1,6,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xb00c00000000000100200000100200300400500600000000000100200000000100000000100200300000100200000000100200300400500600700000100000100000100000100000000100200300400500600700000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 146, 147, 150, 151, 152, 159, 162, 163, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 146, 147, 150, 151, 152, 159, 162, 163, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 6836 (start 16) gridOrder188 := runOrder188

theorem grid : Lift.gate 167 16 16 frame split 54509
    (Carrier.stop 167 schedule gridOrder188) = true := by decide +kernel

theorem entered : Lift.Entry rule 54509 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-22,40,41⟩ 166 16 54509
    (Carrier.stop 167 schedule gridOrder188) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54509 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54509 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 146, 147, 150, 151, 152, 159, 162, 163, 164]

theorem transferred : RawEntry witness split 54509 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54509 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54509 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54509) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54509+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54509) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54509 frame ∧
      Highway (fun i => orbit v (54509+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order188
