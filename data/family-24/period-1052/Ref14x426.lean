import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x426 235 0xd00e00f01000000000100200000100200300400000000000000000100200000000100200000000100000000000000000100000100200300000100200000000000100000000100200000100000100000000100200300000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 19982
#last_grid gridRef14x426 runRef14x426

namespace Ref14x426
def rule := Lift.literal 234 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 181, 182, 184, 186, 189, 190, 192, 193, 194, 197, 201, 203, 204, 205, 206, 207, 209, 210, 213, 214, 217, 218, 219, 220, 221, 226, 229, 230]
def split : Second.Split 12 := ⟨2,10,10,7,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-27),.east⟩
def schedule := 0xd00e00f01000000000100200000100200300400000000000000000100200000000100200000000100000000000000000100000100200300000100200000000000100000000100200000100000100000000100200300000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 181, 182, 184, 186, 189, 190, 192, 193, 194, 197, 201, 203, 204, 205, 206, 207, 209, 210, 213, 214, 217, 218, 219, 220, 221, 226, 229, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=234) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 181, 182, 184, 186, 189, 190, 192, 193, 194, 197, 201, 203, 204, 205, 206, 207, 209, 210, 213, 214, 217, 218, 219, 220, 221, 226, 229, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 19982 (start 24) gridRef14x426 := runRef14x426

theorem grid : Lift.gate 235 15 24 frame split 141406
    (Carrier.stop 235 schedule gridRef14x426) = true := by decide +kernel

theorem entered : Lift.Entry rule 141406 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-30,50,70⟩ 234 24 141406
    (Carrier.stop 235 schedule gridRef14x426) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 141406 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 141406 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 181, 182, 184, 186, 189, 190, 192, 193, 194, 197, 201, 203, 204, 205, 206, 207, 209, 210, 213, 214, 217, 218, 219, 220, 221, 226, 229, 230]

theorem transferred : RawEntry witness split 141406 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 141406 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 141406 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=141406) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (141406+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=141406) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 141406 frame ∧
      Highway (fun i => orbit v (141406+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x426
