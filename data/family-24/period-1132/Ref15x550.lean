import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x550 235 0xe00000000100200000000000100200300400000000100200000100000000000100000000000100000000100000000100000000000100000100000000000000000100000000100200300400500600000000000000000100000100200300000000100200300400500600700800000000100000100200300000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 14878
#last_grid gridRef15x550 runRef15x550

namespace Ref15x550
def rule := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 171, 172, 176, 178, 179, 180, 181, 182, 189, 190, 192, 193, 194, 195, 196, 198, 200, 201, 202, 204, 205, 207, 208, 210, 211, 212, 214, 215, 216, 218, 221, 222, 227, 228, 229, 232, 233]
def split : Second.Split 13 := ⟨7,8,9,3,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00000000100200000000000100200300400000000100200000100000000000100000000000100000000100000000100000000000100000100000000000000000100000000100200300400500600000000000000000100000100200300000000100200300400500600700800000000100000100200300000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 171, 172, 176, 178, 179, 180, 181, 182, 189, 190, 192, 193, 194, 195, 196, 198, 200, 201, 202, 204, 205, 207, 208, 210, 211, 212, 214, 215, 216, 218, 221, 222, 227, 228, 229, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 171, 172, 176, 178, 179, 180, 181, 182, 189, 190, 192, 193, 194, 195, 196, 198, 200, 201, 202, 204, 205, 207, 208, 210, 211, 212, 214, 215, 216, 218, 221, 222, 227, 228, 229, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 14878 (start 24) gridRef15x550 := runRef15x550

theorem grid : Lift.gate 235 20 24 frame split 97329
    (Carrier.stop 235 schedule gridRef15x550) = true := by decide +kernel

theorem entered : Lift.Entry rule 97329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,49,43⟩ 234 24 97329
    (Carrier.stop 235 schedule gridRef15x550) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97329 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 171, 172, 176, 178, 179, 180, 181, 182, 189, 190, 192, 193, 194, 195, 196, 198, 200, 201, 202, 204, 205, 207, 208, 210, 211, 212, 214, 215, 216, 218, 221, 222, 227, 228, 229, 232, 233]

theorem transferred : RawEntry witness split 97329 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97329 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97329+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97329 frame ∧
      Highway (fun i => orbit v (97329+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x550
