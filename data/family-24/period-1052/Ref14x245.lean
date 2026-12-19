import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x245 237 0xd00e00000000000100000000100200000100000000100000100200000100200000000100200300400000000100200000100000000000000100000100000100000000100200300400000000100000000100200300400000100000000100200000000000100000100000100200000000000000100000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 15746
#last_grid gridRef14x245 runRef14x245

namespace Ref14x245
def rule := Lift.literal 236 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 161, 162, 163, 164, 167, 169, 171, 172, 173, 176, 177, 179, 184, 185, 187, 188, 193, 194, 196, 198, 200, 201, 202, 203, 205, 208, 209, 214, 215, 218, 221, 223, 224, 226, 229, 230, 232, 233, 234]
def split : Second.Split 12 := ⟨8,3,1,1,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00000000000100000000100200000100000000100000100200000100200000000100200300400000000100200000100000000000000100000100000100000000100200300400000000100000000100200300400000100000000100200000000000100000100000100200000000000000100000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 161, 162, 163, 164, 167, 169, 171, 172, 173, 176, 177, 179, 184, 185, 187, 188, 193, 194, 196, 198, 200, 201, 202, 203, 205, 208, 209, 214, 215, 218, 221, 223, 224, 226, 229, 230, 232, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=236) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 161, 162, 163, 164, 167, 169, 171, 172, 173, 176, 177, 179, 184, 185, 187, 188, 193, 194, 196, 198, 200, 201, 202, 203, 205, 208, 209, 214, 215, 218, 221, 223, 224, 226, 229, 230, 232, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 15746 (start 25) gridRef14x245 := runRef14x245

theorem grid : Lift.gate 237 35 25 frame split 119302
    (Carrier.stop 237 schedule gridRef14x245) = true := by decide +kernel

theorem entered : Lift.Entry rule 119302 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-30,45,56⟩ 236 25 119302
    (Carrier.stop 237 schedule gridRef14x245) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119302 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119302 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 161, 162, 163, 164, 167, 169, 171, 172, 173, 176, 177, 179, 184, 185, 187, 188, 193, 194, 196, 198, 200, 201, 202, 203, 205, 208, 209, 214, 215, 218, 221, 223, 224, 226, 229, 230, 232, 233, 234]

theorem transferred : RawEntry witness split 119302 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119302 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119302 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=119302) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119302+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=119302) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119302 frame ∧
      Highway (fun i => orbit v (119302+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x245
