import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x823 240 0xf01000000000000100200300400500000000000000100200000100000100200000100200000000000000100200300400500600700800900000100000000000000000000000000100000100000000000000000000100000100200300000100200300400000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 12252
#last_grid gridRef16x823 runRef16x823

namespace Ref16x823
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193, 194, 195, 196, 197, 198, 199, 200, 202, 212, 213, 214, 215, 218, 221, 223, 226, 227, 228, 229, 235, 236, 237]
def split : Second.Split 14 := ⟨7,10,1,4,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-23),.east⟩
def schedule := 0xf01000000000000100200300400500000000000000100200000100000100200000100200000000000000100200300400500600700800900000100000000000000000000000000100000100000000000000000000100000100200300000100200300400000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193, 194, 195, 196, 197, 198, 199, 200, 202, 212, 213, 214, 215, 218, 221, 223, 226, 227, 228, 229, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193, 194, 195, 196, 197, 198, 199, 200, 202, 212, 213, 214, 215, 218, 221, 223, 226, 227, 228, 229, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 12252 (start 23) gridRef16x823 := runRef16x823

theorem grid : Lift.gate 240 15 23 frame split 79570
    (Carrier.stop 240 schedule gridRef16x823) = true := by decide +kernel

theorem entered : Lift.Entry rule 79570 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-26,43,38⟩ 239 23 79570
    (Carrier.stop 240 schedule gridRef16x823) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79570 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79570 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193, 194, 195, 196, 197, 198, 199, 200, 202, 212, 213, 214, 215, 218, 221, 223, 226, 227, 228, 229, 235, 236, 237]

theorem transferred : RawEntry witness split 79570 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79570 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79570 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79570) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79570+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79570) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79570 frame ∧
      Highway (fun i => orbit v (79570+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x823
