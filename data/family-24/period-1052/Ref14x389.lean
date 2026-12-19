import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x389 200 0xd00000000000100000100200300000000000100000100200300000000100000100000100200300000000100000000000000000000000100000100000000100000100200300400500000000000100200300400000100200000000100000000000100000100000100000100000100000100000000100000100200300400000100000100000000100200000000100000100200000100000100000100200000100000000100200000000000100000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 34 "" 16384 9090
#last_grid gridRef14x389 runRef14x389

namespace Ref14x389
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 82, 85, 87, 88, 89, 92, 93, 95, 98, 100, 102, 105, 107, 108, 111, 112, 114, 116, 121, 123, 124, 126, 128, 130, 132, 134, 136, 137, 138, 140, 141, 144, 149, 150, 151, 157, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 177, 179, 181, 182, 186, 188, 189, 190, 194, 196, 197, 198]
def split : Second.Split 12 := ⟨2,7,12,7,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,19),.north⟩
def schedule := 0xd00000000000100000100200300000000000100000100200300000000100000100000100200300000000100000000000000000000000100000100000000100000100200300400500000000000100200300400000100200000000100000000000100000100000100000100000100000100000000100000100200300400000100000100000000100200000000100000100200000100000100000100200000100000000100200000000000100000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 82, 85, 87, 88, 89, 92, 93, 95, 98, 100, 102, 105, 107, 108, 111, 112, 114, 116, 121, 123, 124, 126, 128, 130, 132, 134, 136, 137, 138, 140, 141, 144, 149, 150, 151, 157, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 177, 179, 181, 182, 186, 188, 189, 190, 194, 196, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 82, 85, 87, 88, 89, 92, 93, 95, 98, 100, 102, 105, 107, 108, 111, 112, 114, 116, 121, 123, 124, 126, 128, 130, 132, 134, 136, 137, 138, 140, 141, 144, 149, 150, 151, 157, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 177, 179, 181, 182, 186, 188, 189, 190, 194, 196, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 9090 (start 34) gridRef14x389 := runRef14x389

theorem grid : Lift.gate 200 17 34 frame split 76835
    (Carrier.stop 200 schedule gridRef14x389) = true := by decide +kernel

theorem entered : Lift.Entry rule 76835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-14,49,39⟩ 199 34 76835
    (Carrier.stop 200 schedule gridRef14x389) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76835 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [12, 26, 40, 54, 68, 82, 85, 87, 88, 89, 92, 93, 95, 98, 100, 102, 105, 107, 108, 111, 112, 114, 116, 121, 123, 124, 126, 128, 130, 132, 134, 136, 137, 138, 140, 141, 144, 149, 150, 151, 157, 159, 160, 162, 164, 165, 166, 167, 168, 169, 170, 172, 173, 177, 179, 181, 182, 186, 188, 189, 190, 194, 196, 197, 198]

theorem transferred : RawEntry witness split 76835 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76835 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76835+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76835 frame ∧
      Highway (fun i => orbit v (76835+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x389
