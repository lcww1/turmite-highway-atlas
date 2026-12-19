import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x209 165 0xf00000000000100200000100000000100200000100200300000000000100200000000000000000000100200300000100200000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 3329
#last_grid gridRef16x209 runRef16x209

namespace Ref16x209
def rule := Lift.literal 164 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 134, 138, 139, 140, 141, 142, 143, 146, 147, 148, 152, 155, 156, 158, 161, 162, 163]
def split : Second.Split 14 := ⟨10,12,0,1,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf00000000000100200000100000000100200000100200300000000000100200000000000000000000100200300000100200000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 134, 138, 139, 140, 141, 142, 143, 146, 147, 148, 152, 155, 156, 158, 161, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=164) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 134, 138, 139, 140, 141, 142, 143, 146, 147, 148, 152, 155, 156, 158, 161, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 3329 (start 22) gridRef16x209 := runRef16x209

theorem grid : Lift.gate 165 22 22 frame split 31031
    (Carrier.stop 165 schedule gridRef16x209) = true := by decide +kernel

theorem entered : Lift.Entry rule 31031 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,33,28⟩ 164 22 31031
    (Carrier.stop 165 schedule gridRef16x209) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31031 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31031 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 134, 138, 139, 140, 141, 142, 143, 146, 147, 148, 152, 155, 156, 158, 161, 162, 163]

theorem transferred : RawEntry witness split 31031 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31031 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31031 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31031) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31031+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31031) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31031 frame ∧
      Highway (fun i => orbit v (31031+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x209
