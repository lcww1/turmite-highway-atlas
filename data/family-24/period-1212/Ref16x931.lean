import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x931 245 0xf01001100000100000000000100000000100000100000100200300400500000100000100000100000100200000000100200000100200300000100200000000100000100200300000000000100000100000000100200300000100000000000000100200000000100200300000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 9987
#last_grid gridRef16x931 runRef16x931

namespace Ref16x931
def rule := Lift.literal 244 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 181, 182, 183, 184, 186, 190, 191, 193, 195, 196, 197, 201, 203, 204, 207, 211, 214, 215, 218, 220, 222, 224, 230, 232, 234, 235, 237, 238, 239, 241]
def split : Second.Split 14 := ⟨7,2,13,4,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0xf01001100000100000000000100000000100000100000100200300400500000100000100000100000100200000000100200000100200300000100200000000100000100200300000000000100000100000000100200300000100000000000000100200000000100200300000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 181, 182, 183, 184, 186, 190, 191, 193, 195, 196, 197, 201, 203, 204, 207, 211, 214, 215, 218, 220, 222, 224, 230, 232, 234, 235, 237, 238, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=244) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 181, 182, 183, 184, 186, 190, 191, 193, 195, 196, 197, 201, 203, 204, 207, 211, 214, 215, 218, 220, 222, 224, 230, 232, 234, 235, 237, 238, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 9987 (start 22) gridRef16x931 := runRef16x931

theorem grid : Lift.gate 245 17 22 frame split 72288
    (Carrier.stop 245 schedule gridRef16x931) = true := by decide +kernel

theorem entered : Lift.Entry rule 72288 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-25,39,42⟩ 244 22 72288
    (Carrier.stop 245 schedule gridRef16x931) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72288 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72288 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 181, 182, 183, 184, 186, 190, 191, 193, 195, 196, 197, 201, 203, 204, 207, 211, 214, 215, 218, 220, 222, 224, 230, 232, 234, 235, 237, 238, 239, 241]

theorem transferred : RawEntry witness split 72288 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72288 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72288 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72288) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72288+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72288) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72288 frame ∧
      Highway (fun i => orbit v (72288+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x931
