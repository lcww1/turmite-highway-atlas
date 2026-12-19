import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x612 224 0xd00000100200300400000000000000000100200300000100000000000000000100000000100000000000100200000000100200300400500600000100200300000100000000100000000000100000000100000000000000100000000100200000100200000100200300400000000000100000000100000100200000100200000100000000100000100200300000100000100000000100200300000100000000000100000100000100200000100000100200000100200000100000100000000100200300400500600000100200000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 15788
#last_grid gridRef14x612 runRef14x612

namespace Ref14x612
def rule := Lift.literal 223 [12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 179, 181, 185, 192, 193, 196, 197, 198, 200, 201, 203, 204, 205, 206, 207, 209, 213, 214, 215, 216, 217, 222]
def split : Second.Split 12 := ⟨5,7,11,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,8),.west⟩
def schedule := 0xd00000100200300400000000000000000100200300000100000000000000000100000000100000000000100200000000100200300400500600000100200300000100000000100000000000100000000100000000000000100000000100200000100200000100200300400000000000100000000100000100200000100200000100000000100000100200300000100000100000000100200300000100000000000100000100000100200000100000100200000100200000100000100000000100200300400500600000100200000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 179, 181, 185, 192, 193, 196, 197, 198, 200, 201, 203, 204, 205, 206, 207, 209, 213, 214, 215, 216, 217, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=223) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 179, 181, 185, 192, 193, 196, 197, 198, 200, 201, 203, 204, 205, 206, 207, 209, 213, 214, 215, 216, 217, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 15788 (start 28) gridRef14x612 := runRef14x612

theorem grid : Lift.gate 224 29 28 frame split 110212
    (Carrier.stop 224 schedule gridRef14x612) = true := by decide +kernel

theorem entered : Lift.Entry rule 110212 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-21,46,47⟩ 223 28 110212
    (Carrier.stop 224 schedule gridRef14x612) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110212 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110212 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 179, 181, 185, 192, 193, 196, 197, 198, 200, 201, 203, 204, 205, 206, 207, 209, 213, 214, 215, 216, 217, 222]

theorem transferred : RawEntry witness split 110212 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110212 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110212 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=110212) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110212+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=110212) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110212 frame ∧
      Highway (fun i => orbit v (110212+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x612
