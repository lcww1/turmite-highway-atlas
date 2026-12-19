import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x375 170 0xd00e00000000000100000000100000100000000000100000000000100000000100200300400000100200000100000100200300000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2253
#last_grid gridRef14x375 runRef14x375

namespace Ref14x375
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 163, 165, 166, 167]
def split : Second.Split 12 := ⟨2,6,11,7,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xd00e00000000000100000000100000100000000000100000000000100000000100200300400000100200000100000100200300000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 163, 165, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 163, 165, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 2253 (start 12) gridRef14x375 := runRef14x375

theorem grid : Lift.gate 170 17 12 frame split 28040
    (Carrier.stop 170 schedule gridRef14x375) = true := by decide +kernel

theorem entered : Lift.Entry rule 28040 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,30,30⟩ 169 12 28040
    (Carrier.stop 170 schedule gridRef14x375) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28040 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28040 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 163, 165, 166, 167]

theorem transferred : RawEntry witness split 28040 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28040 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28040 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28040) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28040+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28040) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28040 frame ∧
      Highway (fun i => orbit v (28040+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x375
