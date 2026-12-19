import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x011 201 0xd00e00f01001101201301401500000100000000000000100000000100000000100200300000100000000100000000000000100200000000000100200000100200000000000000000000000100200300400500000000000100000100000000000000100200000000100000100200300400500000000100200000100000000000100000000000000000100000000100200300400000100000100200300000100200000100000000000000100200000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 8230
#last_grid gridRef14x011 runRef14x011

namespace Ref14x011
def rule := Lift.literal 200 [12, 26, 40, 54, 68, 83, 85, 88, 89, 90, 91, 93, 96, 100, 102, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 120, 123, 124, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 145, 151, 152, 153, 154, 155, 156, 157, 160, 163, 164, 165, 168, 169, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 187, 188, 189, 191]
def split : Second.Split 12 := ⟨9,10,1,0,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-7),.east⟩
def schedule := 0xd00e00f01001101201301401500000100000000000000100000000100000000100200300000100000000100000000000000100200000000000100200000100200000000000000000000000100200300400500000000000100000100000000000000100200000000100000100200300400500000000100200000100000000000100000000000000000100000000100200300400000100000100200300000100200000100000000000000100200000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[12, 26, 40, 54, 68, 83, 85, 88, 89, 90, 91, 93, 96, 100, 102, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 120, 123, 124, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 145, 151, 152, 153, 154, 155, 156, 157, 160, 163, 164, 165, 168, 169, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 187, 188, 189, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=200) (rs:=[12, 26, 40, 54, 68, 83, 85, 88, 89, 90, 91, 93, 96, 100, 102, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 120, 123, 124, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 145, 151, 152, 153, 154, 155, 156, 157, 160, 163, 164, 165, 168, 169, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 187, 188, 189, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 8230 (start 24) gridRef14x011 := runRef14x011

theorem grid : Lift.gate 201 20 24 frame split 68070
    (Carrier.stop 201 schedule gridRef14x011) = true := by decide +kernel

theorem entered : Lift.Entry rule 68070 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,39,41⟩ 200 24 68070
    (Carrier.stop 201 schedule gridRef14x011) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68070 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68070 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [12, 26, 40, 54, 68, 83, 85, 88, 89, 90, 91, 93, 96, 100, 102, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 120, 123, 124, 130, 132, 133, 136, 137, 138, 139, 141, 143, 144, 145, 151, 152, 153, 154, 155, 156, 157, 160, 163, 164, 165, 168, 169, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 187, 188, 189, 191]

theorem transferred : RawEntry witness split 68070 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68070 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68070 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=68070) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68070+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=68070) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68070 frame ∧
      Highway (fun i => orbit v (68070+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x011
