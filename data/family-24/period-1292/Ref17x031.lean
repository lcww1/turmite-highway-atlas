import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x031 232 0x1001101200000000100000100200000000000000000100000100200300400500600700000100000000000000000000000000000100200000000000000100200300000100000100000100000000000000100000100000100000000000000100200000100000100000000000000100200000000000000100200000000000000000000000100000100200300400000100200000100000100000100200000000000100200000100200000000100000100200300400000000000100200000000100200000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 12322
#last_grid gridRef17x031 runRef17x031

namespace Ref17x031
def rule := Lift.literal 231 [15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 221, 222, 225, 227, 228]
def split : Second.Split 15 := ⟨12,12,0,0,1,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-4),.south⟩
def schedule := 0x1001101200000000100000100200000000000000000100000100200300400500600700000100000000000000000000000000000100200000000000000100200300000100000100000100000000000000100000100000100000000000000100200000100000100000000000000100200000000000000100200000000000000000000000100000100200300400000100200000100000100000100200000000000100200000100200000000100000100200300400000000000100200000000100200000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 221, 222, 225, 227, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=231) (rs:=[15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 221, 222, 225, 227, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 12322 (start 26) gridRef17x031 := runRef17x031

theorem grid : Lift.gate 232 23 26 frame split 91101
    (Carrier.stop 232 schedule gridRef17x031) = true := by decide +kernel

theorem entered : Lift.Entry rule 91101 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,43,43⟩ 231 26 91101
    (Carrier.stop 232 schedule gridRef17x031) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91101 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91101 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 221, 222, 225, 227, 228]

theorem transferred : RawEntry witness split 91101 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91101 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91101 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=91101) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91101+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=91101) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91101 frame ∧
      Highway (fun i => orbit v (91101+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x031
