import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x304 237 0x1000000000000000100200000000000000100000000100200300400500600700000000100200300000100000100000000000100200000100000000100200300400500000100000100200000000000000000100200000100000100200000000000000000100200000100200000100200300400000100000000100200000000000100200000000000100000100000100200000000100000100000000000000100200000000100000000000000000000100200300000000000100000100000000000100000100000100200300000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 10080
#last_grid gridRef17x304 runRef17x304

namespace Ref17x304
def rule := Lift.literal 236 [15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 184, 185, 186, 187, 190, 192, 198, 199, 201, 204, 205, 206, 208, 210, 214, 215, 223, 224, 226, 227, 228, 229, 232, 233, 234, 235]
def split : Second.Split 15 := ⟨1,5,0,11,8,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-4),.south⟩
def schedule := 0x1000000000000000100200000000000000100000000100200300400500600700000000100200300000100000100000000000100200000100000000100200300400500000100000100200000000000000000100200000100000100200000000000000000100200000100200000100200300400000100000000100200000000000100200000000000100000100000100200000000100000100000000000000100200000000100000000000000000000100200300000000000100000100000000000100000100000100200300000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 184, 185, 186, 187, 190, 192, 198, 199, 201, 204, 205, 206, 208, 210, 214, 215, 223, 224, 226, 227, 228, 229, 232, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=236) (rs:=[15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 184, 185, 186, 187, 190, 192, 198, 199, 201, 204, 205, 206, 208, 210, 214, 215, 223, 224, 226, 227, 228, 229, 232, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 10080 (start 28) gridRef17x304 := runRef17x304

theorem grid : Lift.gate 237 18 28 frame split 74845
    (Carrier.stop 237 schedule gridRef17x304) = true := by decide +kernel

theorem entered : Lift.Entry rule 74845 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-10,42,35⟩ 236 28 74845
    (Carrier.stop 237 schedule gridRef17x304) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74845 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74845 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 184, 185, 186, 187, 190, 192, 198, 199, 201, 204, 205, 206, 208, 210, 214, 215, 223, 224, 226, 227, 228, 229, 232, 233, 234, 235]

theorem transferred : RawEntry witness split 74845 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74845 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74845 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74845) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74845+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74845) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74845 frame ∧
      Highway (fun i => orbit v (74845+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x304
