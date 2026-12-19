import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1157 229 0xf00000000100000100000100000100200000000100000000100200000000000100200300000100200300400500000000000100000000000000000000000100000000000100000000100200300400500600000000000100200300400500000100000100000000000000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 10140
#last_grid gridRef16x1157 runRef16x1157

namespace Ref16x1157
def rule := Lift.literal 228 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164, 166, 172, 173, 174, 181, 182, 184, 185, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 204, 208, 209, 210, 213, 214, 216, 217, 220, 222, 224, 226, 227]
def split : Second.Split 14 := ⟨6,0,12,5,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-16),.south⟩
def schedule := 0xf00000000100000100000100000100200000000100000000100200000000000100200300000100200300400500000000000100000000000000000000000100000000000100000000100200300400500600000000000100200300400500000100000100000000000000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164, 166, 172, 173, 174, 181, 182, 184, 185, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 204, 208, 209, 210, 213, 214, 216, 217, 220, 222, 224, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=228) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164, 166, 172, 173, 174, 181, 182, 184, 185, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 204, 208, 209, 210, 213, 214, 216, 217, 220, 222, 224, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 10140 (start 26) gridRef16x1157 := runRef16x1157

theorem grid : Lift.gate 229 13 26 frame split 88461
    (Carrier.stop 229 schedule gridRef16x1157) = true := by decide +kernel

theorem entered : Lift.Entry rule 88461 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-17,40,51⟩ 228 26 88461
    (Carrier.stop 229 schedule gridRef16x1157) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88461 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88461 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 160, 161, 162, 164, 166, 172, 173, 174, 181, 182, 184, 185, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 204, 208, 209, 210, 213, 214, 216, 217, 220, 222, 224, 226, 227]

theorem transferred : RawEntry witness split 88461 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88461 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88461 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=88461) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88461+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=88461) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88461 frame ∧
      Highway (fun i => orbit v (88461+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1157
