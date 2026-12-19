import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x662 229 0xe00000000100200300000100200000100200300400000100200300000100000000000000100200300400500000000100000100200000100200300000000000100000000100000100200300000100000100200000100000000100000100000100000000000000100200300000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 10109
#last_grid gridRef15x662 runRef15x662

namespace Ref15x662
def rule := Lift.literal 228 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 163, 164, 166, 168, 170, 171, 173, 176, 178, 182, 184, 185, 187, 188, 189, 193, 196, 198, 199, 205, 206, 207, 208, 210, 214, 219, 222, 226, 227]
def split : Second.Split 13 := ⟨3,11,4,7,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000100200300000100200000100200300400000100200300000100000000000000100200300400500000000100000100200000100200300000000000100000000100000100200300000100000100200000100000000100000100000100000000000000100200300000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 163, 164, 166, 168, 170, 171, 173, 176, 178, 182, 184, 185, 187, 188, 189, 193, 196, 198, 199, 205, 206, 207, 208, 210, 214, 219, 222, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=228) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 163, 164, 166, 168, 170, 171, 173, 176, 178, 182, 184, 185, 187, 188, 189, 193, 196, 198, 199, 205, 206, 207, 208, 210, 214, 219, 222, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 10109 (start 16) gridRef15x662 := runRef15x662

theorem grid : Lift.gate 229 16 16 frame split 65815
    (Carrier.stop 229 schedule gridRef15x662) = true := by decide +kernel

theorem entered : Lift.Entry rule 65815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-21,35,38⟩ 228 16 65815
    (Carrier.stop 229 schedule gridRef15x662) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65815 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65815 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 163, 164, 166, 168, 170, 171, 173, 176, 178, 182, 184, 185, 187, 188, 189, 193, 196, 198, 199, 205, 206, 207, 208, 210, 214, 219, 222, 226, 227]

theorem transferred : RawEntry witness split 65815 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65815 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65815 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65815) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65815+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65815) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65815 frame ∧
      Highway (fun i => orbit v (65815+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x662
