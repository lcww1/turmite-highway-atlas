import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x105 231 0xd00000100000000100200300400000100200300000100200300400000000000100200300400500000100000000000100200300400500600000000100200000100200300000000100200000000100000000100000100200300400500600700800000000000100000000000000000000100000000000000100200000000000000000000000000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 7471
#last_grid gridRef14x105 runRef14x105

namespace Ref14x105
def rule := Lift.literal 230 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 123, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 166, 175, 177, 178, 180, 181, 184, 185, 189, 192, 193, 200, 201, 202, 204, 210, 211, 212, 217, 221, 226, 227, 229]
def split : Second.Split 12 := ⟨0,8,1,9,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,-25),.south⟩
def schedule := 0xd00000100000000100200300400000100200300000100200300400000000000100200300400500000100000000000100200300400500600000000100200000100200300000000100200000000100000000100000100200300400500600700800000000000100000000000000000000100000000000000100200000000000000000000000000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 123, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 166, 175, 177, 178, 180, 181, 184, 185, 189, 192, 193, 200, 201, 202, 204, 210, 211, 212, 217, 221, 226, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=230) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 123, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 166, 175, 177, 178, 180, 181, 184, 185, 189, 192, 193, 200, 201, 202, 204, 210, 211, 212, 217, 221, 226, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 7471 (start 17) gridRef14x105 := runRef14x105

theorem grid : Lift.gate 231 13 17 frame split 73907
    (Carrier.stop 231 schedule gridRef14x105) = true := by decide +kernel

theorem entered : Lift.Entry rule 73907 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-26,41,50⟩ 230 17 73907
    (Carrier.stop 231 schedule gridRef14x105) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73907 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73907 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 123, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 166, 175, 177, 178, 180, 181, 184, 185, 189, 192, 193, 200, 201, 202, 204, 210, 211, 212, 217, 221, 226, 227, 229]

theorem transferred : RawEntry witness split 73907 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73907 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73907 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=73907) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73907+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=73907) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73907 frame ∧
      Highway (fun i => orbit v (73907+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x105
