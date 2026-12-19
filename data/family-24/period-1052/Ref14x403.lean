import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x403 161 0xd00e00f00000000000100000000000100200300400500600700000000100200300400500000100000000100000000000100200300000000000100000000100000100200000100200000000100200300000100200000000000100000100000100200000000000000000000000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 4158
#last_grid gridRef14x403 runRef14x403

namespace Ref14x403
def rule := Lift.literal 160 [12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 151, 152, 153, 155, 156, 157]
def split : Second.Split 12 := ⟨2,9,0,7,1,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-2),.west⟩
def schedule := 0xd00e00f00000000000100000000000100200300400500600700000000100200300400500000100000000100000000000100200300000000000100000000100000100200000100200000000100200300000100200000000000100000100000100200000000000000000000000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 151, 152, 153, 155, 156, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=160) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 151, 152, 153, 155, 156, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 4158 (start 19) gridRef14x403 := runRef14x403

theorem grid : Lift.gate 161 30 19 frame split 43524
    (Carrier.stop 161 schedule gridRef14x403) = true := by decide +kernel

theorem entered : Lift.Entry rule 43524 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,34,36⟩ 160 19 43524
    (Carrier.stop 161 schedule gridRef14x403) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43524 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43524 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 151, 152, 153, 155, 156, 157]

theorem transferred : RawEntry witness split 43524 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43524 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43524 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=43524) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43524+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=43524) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43524 frame ∧
      Highway (fun i => orbit v (43524+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x403
