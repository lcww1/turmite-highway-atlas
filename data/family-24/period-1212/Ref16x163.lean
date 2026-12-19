import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x163 185 0xf00000100000100200000100200000000100000000000100200300400000000000100000100200300400000000000100200000100000000100000100200000000100200300000100200300400500600700800900a00000000000100000000100200300400500000000000100000000000000000000000100000000100000000100200000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 4193
#last_grid gridRef16x163 runRef16x163

namespace Ref16x163
def rule := Lift.literal 184 [14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 170, 171, 172, 174, 175, 178, 181, 183]
def split : Second.Split 14 := ⟨11,2,1,0,10,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xf00000100000100200000100200000000100000000000100200300400000000000100000100200300400000000000100200000100000000100000100200000000100200300000100200300400500600700800900a00000000000100000000100200300400500000000000100000000000000000000000100000000100000000100200000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 170, 171, 172, 174, 175, 178, 181, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=184) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 170, 171, 172, 174, 175, 178, 181, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 4193 (start 23) gridRef16x163 := runRef16x163

theorem grid : Lift.gate 185 13 23 frame split 45519
    (Carrier.stop 185 schedule gridRef16x163) = true := by decide +kernel

theorem entered : Lift.Entry rule 45519 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,34,37⟩ 184 23 45519
    (Carrier.stop 185 schedule gridRef16x163) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45519 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45519 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 122, 123, 125, 126, 127, 138, 142, 143, 146, 148, 149, 151, 154, 155, 156, 161, 163, 164, 165, 170, 171, 172, 174, 175, 178, 181, 183]

theorem transferred : RawEntry witness split 45519 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45519 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45519 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45519) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45519+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45519) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45519 frame ∧
      Highway (fun i => orbit v (45519+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x163
