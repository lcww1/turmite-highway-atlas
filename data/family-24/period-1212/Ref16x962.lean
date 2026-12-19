import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x962 170 0xf01001101201300000100000000000000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 3780
#last_grid gridRef16x962 runRef16x962

namespace Ref16x962
def rule := Lift.literal 169 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164]
def split : Second.Split 14 := ⟨7,0,12,4,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xf01001101201300000100000000000000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=169) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3780 (start 20) gridRef16x962 := runRef16x962

theorem grid : Lift.gate 170 13 20 frame split 38545
    (Carrier.stop 170 schedule gridRef16x962) = true := by decide +kernel

theorem entered : Lift.Entry rule 38545 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,33,33⟩ 169 20 38545
    (Carrier.stop 170 schedule gridRef16x962) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38545 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38545 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164]

theorem transferred : RawEntry witness split 38545 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38545 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38545 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38545) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38545+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38545) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38545 frame ∧
      Highway (fun i => orbit v (38545+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x962
