import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x911 195 0x1000000100200300400000000100200000000000100200000000100200300400000000100200300400000100200000000100000100200000000000000100000000100200300400000000100000100000100200300000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 4131
#last_grid gridRef17x911 runRef17x911

namespace Ref17x911
def rule := Lift.literal 194 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 142, 144, 146, 147, 152, 153, 155, 156, 157, 158, 161, 163, 164, 167, 172, 173, 178, 179, 182, 183, 184, 187, 188, 193]
def split : Second.Split 15 := ⟨8,13,0,4,0,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1000000100200300400000000100200000000000100200000000100200300400000000100200300400000100200000000100000100200000000000000100000000100200300400000000100000100000100200300000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 142, 144, 146, 147, 152, 153, 155, 156, 157, 158, 161, 163, 164, 167, 172, 173, 178, 179, 182, 183, 184, 187, 188, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=194) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 142, 144, 146, 147, 152, 153, 155, 156, 157, 158, 161, 163, 164, 167, 172, 173, 178, 179, 182, 183, 184, 187, 188, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 4131 (start 22) gridRef17x911 := runRef17x911

theorem grid : Lift.gate 195 21 22 frame split 39647
    (Carrier.stop 195 schedule gridRef17x911) = true := by decide +kernel

theorem entered : Lift.Entry rule 39647 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-14,33,29⟩ 194 22 39647
    (Carrier.stop 195 schedule gridRef17x911) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39647 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39647 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 142, 144, 146, 147, 152, 153, 155, 156, 157, 158, 161, 163, 164, 167, 172, 173, 178, 179, 182, 183, 184, 187, 188, 193]

theorem transferred : RawEntry witness split 39647 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39647 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39647 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39647) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39647+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39647) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39647 frame ∧
      Highway (fun i => orbit v (39647+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x911
