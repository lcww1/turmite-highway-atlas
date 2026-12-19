import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x344 167 0xf01000000000000000000100200300000000000100000000000000100000000000000000000100200300400500000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 3471
#last_grid gridRef16x344 runRef16x344

namespace Ref16x344
def rule := Lift.literal 166 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 142, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 160, 161, 162, 163, 164]
def split : Second.Split 14 := ⟨10,3,0,1,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf01000000000000000000100200300000000000100000000000000100000000000000000000100200300400500000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 142, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 160, 161, 162, 163, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=166) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 142, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 160, 161, 162, 163, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 3471 (start 21) gridRef16x344 := runRef16x344

theorem grid : Lift.gate 167 19 21 frame split 31547
    (Carrier.stop 167 schedule gridRef16x344) = true := by decide +kernel

theorem entered : Lift.Entry rule 31547 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-12,29,26⟩ 166 21 31547
    (Carrier.stop 167 schedule gridRef16x344) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31547 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31547 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 142, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 160, 161, 162, 163, 164]

theorem transferred : RawEntry witness split 31547 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31547 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31547 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31547) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31547+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31547) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31547 frame ∧
      Highway (fun i => orbit v (31547+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x344
