import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x331 239 0xf01000000100200300400500000000000000000000100000100200000100000000100000100000000000100000100200000000000000000000100200300000100000100000000100200300400000100200300400500000000000000100200000100200300400500600000100200000100200300400500000000100000000100200300000000000100200300000100000100000100000100000100200000000000000000000100200000100200300000000100000000000000100200000000100000100200300000000100000100000000100200000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 13220
#last_grid gridRef16x331 runRef16x331

namespace Ref16x331
def rule := Lift.literal 238 [14, 30, 46, 62, 78, 95, 96, 97, 100, 101, 103, 105, 106, 110, 112, 113, 116, 117, 118, 119, 121, 122, 126, 129, 130, 131, 132, 133, 134, 137, 139, 141, 143, 145, 149, 150, 151, 155, 156, 158, 159, 165, 168, 175, 178, 179, 180, 181, 187, 192, 193, 195, 197, 201, 202, 203, 204, 205, 206, 209, 211, 212, 213, 215, 217, 218, 220, 223, 225, 226, 227, 228, 229, 230, 236]
def split : Second.Split 14 := ⟨10,3,13,1,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-2),.west⟩
def schedule := 0xf01000000100200300400500000000000000000000100000100200000100000000100000100000000000100000100200000000000000000000100200300000100000100000000100200300400000100200300400500000000000000100200000100200300400500600000100200000100200300400500000000100000000100200300000000000100200300000100000100000100000100000100200000000000000000000100200000100200300000000100000000000000100200000000100000100200300000000100000100000000100200000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[14, 30, 46, 62, 78, 95, 96, 97, 100, 101, 103, 105, 106, 110, 112, 113, 116, 117, 118, 119, 121, 122, 126, 129, 130, 131, 132, 133, 134, 137, 139, 141, 143, 145, 149, 150, 151, 155, 156, 158, 159, 165, 168, 175, 178, 179, 180, 181, 187, 192, 193, 195, 197, 201, 202, 203, 204, 205, 206, 209, 211, 212, 213, 215, 217, 218, 220, 223, 225, 226, 227, 228, 229, 230, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=238) (rs:=[14, 30, 46, 62, 78, 95, 96, 97, 100, 101, 103, 105, 106, 110, 112, 113, 116, 117, 118, 119, 121, 122, 126, 129, 130, 131, 132, 133, 134, 137, 139, 141, 143, 145, 149, 150, 151, 155, 156, 158, 159, 165, 168, 175, 178, 179, 180, 181, 187, 192, 193, 195, 197, 201, 202, 203, 204, 205, 206, 209, 211, 212, 213, 215, 217, 218, 220, 223, 225, 226, 227, 228, 229, 230, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 13220 (start 29) gridRef16x331 := runRef16x331

theorem grid : Lift.gate 239 39 29 frame split 104296
    (Carrier.stop 239 schedule gridRef16x331) = true := by decide +kernel

theorem entered : Lift.Entry rule 104296 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-16,44,42⟩ 238 29 104296
    (Carrier.stop 239 schedule gridRef16x331) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104296 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104296 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [14, 30, 46, 62, 78, 95, 96, 97, 100, 101, 103, 105, 106, 110, 112, 113, 116, 117, 118, 119, 121, 122, 126, 129, 130, 131, 132, 133, 134, 137, 139, 141, 143, 145, 149, 150, 151, 155, 156, 158, 159, 165, 168, 175, 178, 179, 180, 181, 187, 192, 193, 195, 197, 201, 202, 203, 204, 205, 206, 209, 211, 212, 213, 215, 217, 218, 220, 223, 225, 226, 227, 228, 229, 230, 236]

theorem transferred : RawEntry witness split 104296 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104296 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104296 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104296) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104296+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104296) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104296 frame ∧
      Highway (fun i => orbit v (104296+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x331
