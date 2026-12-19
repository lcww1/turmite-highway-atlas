import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x853 216 0xf00000100000100000000100000100200300400000100000100000000000100200300000000000000000100000100000100200300000000000000100200300000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 6093
#last_grid gridRef16x853 runRef16x853

namespace Ref16x853
def rule := Lift.literal 215 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 184, 186, 188, 189, 190, 191, 192, 196, 197, 198, 200, 202, 207, 209, 210, 212, 214]
def split : Second.Split 14 := ⟨4,4,13,7,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-22),.east⟩
def schedule := 0xf00000100000100000000100000100200300400000100000100000000000100200300000000000000000100000100000100200300000000000000100200300000000100200300400500600700000100200000100000100200300400500600000000000000100000000000100000100200300000100000100200300400500000000000100000000100000000000100200000000000000000000100200000000000100000000000100200000100200000000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 184, 186, 188, 189, 190, 191, 192, 196, 197, 198, 200, 202, 207, 209, 210, 212, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=215) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 184, 186, 188, 189, 190, 191, 192, 196, 197, 198, 200, 202, 207, 209, 210, 212, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6093 (start 19) gridRef16x853 := runRef16x853

theorem grid : Lift.gate 216 15 19 frame split 50676
    (Carrier.stop 216 schedule gridRef16x853) = true := by decide +kernel

theorem entered : Lift.Entry rule 50676 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,37,36⟩ 215 19 50676
    (Carrier.stop 216 schedule gridRef16x853) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50676 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50676 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 99, 102, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 129, 130, 131, 137, 139, 143, 145, 146, 147, 149, 150, 151, 152, 159, 161, 164, 172, 173, 177, 178, 179, 180, 184, 186, 188, 189, 190, 191, 192, 196, 197, 198, 200, 202, 207, 209, 210, 212, 214]

theorem transferred : RawEntry witness split 50676 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50676 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50676 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50676) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50676+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50676) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50676 frame ∧
      Highway (fun i => orbit v (50676+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x853
