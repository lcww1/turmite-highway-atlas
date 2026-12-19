import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x519 131 0xd00e00f01001100000100000000100200300000100000000000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1189
#last_grid gridRef14x519 runRef14x519

namespace Ref14x519
def rule := Lift.literal 130 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 122, 123, 125]
def split : Second.Split 12 := ⟨3,6,12,6,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01001100000100000000100200300000100000000000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 122, 123, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=130) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 122, 123, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 1189 (start 11) gridRef14x519 := runRef14x519

theorem grid : Lift.gate 131 13 11 frame split 15219
    (Carrier.stop 131 schedule gridRef14x519) = true := by decide +kernel

theorem entered : Lift.Entry rule 15219 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 130 11 15219
    (Carrier.stop 131 schedule gridRef14x519) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15219 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15219 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 115, 116, 118, 122, 123, 125]

theorem transferred : RawEntry witness split 15219 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15219 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15219 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=15219) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15219+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=15219) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15219 frame ∧
      Highway (fun i => orbit v (15219+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x519
