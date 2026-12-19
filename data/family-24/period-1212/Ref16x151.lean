import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x151 208 0xf00000000000100200300400000000000000100200000000100000100000000000100000000100200000000000000100200300000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 5428
#last_grid gridRef16x151 runRef16x151

namespace Ref16x151
def rule := Lift.literal 207 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 183, 184, 186, 187, 188, 190, 192, 193, 196, 197, 198, 199, 204, 205, 206]
def split : Second.Split 14 := ⟨0,10,1,11,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-21),.east⟩
def schedule := 0xf00000000000100200300400000000000000100200000000100000100000000000100000000100200000000000000100200300000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 183, 184, 186, 187, 188, 190, 192, 193, 196, 197, 198, 199, 204, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=207) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 183, 184, 186, 187, 188, 190, 192, 193, 196, 197, 198, 199, 204, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 5428 (start 17) gridRef16x151 := runRef16x151

theorem grid : Lift.gate 208 15 17 frame split 44514
    (Carrier.stop 208 schedule gridRef16x151) = true := by decide +kernel

theorem entered : Lift.Entry rule 44514 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-24,34,35⟩ 207 17 44514
    (Carrier.stop 208 schedule gridRef16x151) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44514 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44514 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 183, 184, 186, 187, 188, 190, 192, 193, 196, 197, 198, 199, 204, 205, 206]

theorem transferred : RawEntry witness split 44514 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44514 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44514 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=44514) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44514+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=44514) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44514 frame ∧
      Highway (fun i => orbit v (44514+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x151
