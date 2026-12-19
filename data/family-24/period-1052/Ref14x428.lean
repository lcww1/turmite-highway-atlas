import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x428 181 0xd00000000000000100200000000000000000000100200300000000000000000100000000100200300000000000100000000100000000100200000100200300400500000000000000100200000000100200000100000000100000100000000100200300000000100000100000000000100200000000100000000000100200300400000000100200300400500600700800000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 3991
#last_grid gridRef14x428 runRef14x428

namespace Ref14x428
def rule := Lift.literal 180 [12, 26, 40, 54, 68, 82, 84, 93, 94, 99, 100, 101, 103, 104, 107, 108, 109, 111, 113, 114, 118, 119, 121, 123, 124, 126, 129, 130, 133, 134, 135, 136, 142, 145, 146, 148, 149, 151, 152, 153, 157, 158, 160, 161, 162, 163, 164, 168, 169, 170, 171, 172, 173, 176, 177, 178, 179]
def split : Second.Split 12 := ⟨2,10,12,7,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xd00000000000000100200000000000000000000100200300000000000000000100000000100200300000000000100000000100000000100200000100200300400500000000000000100200000000100200000100000000100000100000000100200300000000100000100000000000100200000000100000000000100200300400000000100200300400500600700800000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[12, 26, 40, 54, 68, 82, 84, 93, 94, 99, 100, 101, 103, 104, 107, 108, 109, 111, 113, 114, 118, 119, 121, 123, 124, 126, 129, 130, 133, 134, 135, 136, 142, 145, 146, 148, 149, 151, 152, 153, 157, 158, 160, 161, 162, 163, 164, 168, 169, 170, 171, 172, 173, 176, 177, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=180) (rs:=[12, 26, 40, 54, 68, 82, 84, 93, 94, 99, 100, 101, 103, 104, 107, 108, 109, 111, 113, 114, 118, 119, 121, 123, 124, 126, 129, 130, 133, 134, 135, 136, 142, 145, 146, 148, 149, 151, 152, 153, 157, 158, 160, 161, 162, 163, 164, 168, 169, 170, 171, 172, 173, 176, 177, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 3991 (start 17) gridRef14x428 := runRef14x428

theorem grid : Lift.gate 181 23 17 frame split 39253
    (Carrier.stop 181 schedule gridRef14x428) = true := by decide +kernel

theorem entered : Lift.Entry rule 39253 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,35,35⟩ 180 17 39253
    (Carrier.stop 181 schedule gridRef14x428) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39253 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39253 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [12, 26, 40, 54, 68, 82, 84, 93, 94, 99, 100, 101, 103, 104, 107, 108, 109, 111, 113, 114, 118, 119, 121, 123, 124, 126, 129, 130, 133, 134, 135, 136, 142, 145, 146, 148, 149, 151, 152, 153, 157, 158, 160, 161, 162, 163, 164, 168, 169, 170, 171, 172, 173, 176, 177, 178, 179]

theorem transferred : RawEntry witness split 39253 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39253 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39253 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39253) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39253+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39253) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39253 frame ∧
      Highway (fun i => orbit v (39253+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x428
