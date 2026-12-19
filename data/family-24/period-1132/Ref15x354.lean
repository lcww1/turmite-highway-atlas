import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x354 216 0xe00000000000000100200000100000000000100200000100000000100200300000100000100200000100000100200300000100200300000000100200000000100000100000100200000100200000100000000000100000100200000100200000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 10188
#last_grid gridRef15x354 runRef15x354

namespace Ref15x354
def rule := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 160, 161, 162, 164, 167, 170, 172, 174, 175, 178, 179, 183, 187, 189, 192, 194, 198, 199, 201, 204, 205, 206, 208, 211, 212, 213, 214]
def split : Second.Split 13 := ⟨8,10,9,2,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00000000000000100200000100000000000100200000100000000100200300000100000100200000100000100200300000100200300000000100200000000100000100000100200000100200000100000000000100000100200000100200000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 160, 161, 162, 164, 167, 170, 172, 174, 175, 178, 179, 183, 187, 189, 192, 194, 198, 199, 201, 204, 205, 206, 208, 211, 212, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 160, 161, 162, 164, 167, 170, 172, 174, 175, 178, 179, 183, 187, 189, 192, 194, 198, 199, 201, 204, 205, 206, 208, 211, 212, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 10188 (start 19) gridRef15x354 := runRef15x354

theorem grid : Lift.gate 216 17 19 frame split 75189
    (Carrier.stop 216 schedule gridRef15x354) = true := by decide +kernel

theorem entered : Lift.Entry rule 75189 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,39,45⟩ 215 19 75189
    (Carrier.stop 216 schedule gridRef15x354) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75189 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75189 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 160, 161, 162, 164, 167, 170, 172, 174, 175, 178, 179, 183, 187, 189, 192, 194, 198, 199, 201, 204, 205, 206, 208, 211, 212, 213, 214]

theorem transferred : RawEntry witness split 75189 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75189 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75189 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75189) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75189+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75189) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75189 frame ∧
      Highway (fun i => orbit v (75189+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x354
