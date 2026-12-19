import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1048 196 0xf01000000100000100000000000000000000100000100200300000100200300400000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 4835
#last_grid gridRef16x1048 runRef16x1048

namespace Ref16x1048
def rule := Lift.literal 195 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193]
def split : Second.Split 14 := ⟨5,4,13,6,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-22),.east⟩
def schedule := 0xf01000000100000100000000000000000000100000100200300000100200300400000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=195) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 4835 (start 17) gridRef16x1048 := runRef16x1048

theorem grid : Lift.gate 196 15 17 frame split 43596
    (Carrier.stop 196 schedule gridRef16x1048) = true := by decide +kernel

theorem entered : Lift.Entry rule 43596 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-25,35,36⟩ 195 17 43596
    (Carrier.stop 196 schedule gridRef16x1048) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43596 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43596 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 178, 182, 184, 185, 186, 187, 188, 189, 191, 193]

theorem transferred : RawEntry witness split 43596 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43596 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43596 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43596) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43596+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43596) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43596 frame ∧
      Highway (fun i => orbit v (43596+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1048
