import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x016 251 0x1001101200000100000000100000000000000000100000100200300400500000000000000000100200300000100000000000000100000100200000100200000000000000000000100000100200300400000000000100000100000000000100200300400500000000000100200300400000100000100000100000000000100200000000000100000000100000000100200000100000000100000100200000100000000100200300400500000100000100000000100200000100200300400500600700000100200000000000100000000000100200300400500000000000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 6287
#last_grid gridRef17x016 runRef17x016

namespace Ref17x016
def rule := Lift.literal 250 [15, 32, 49, 66, 83, 99, 100, 102, 104, 105, 106, 112, 113, 114, 116, 117, 118, 121, 129, 132, 133, 135, 137, 143, 144, 146, 149, 151, 152, 154, 157, 158, 160, 161, 163, 164, 165, 168, 169, 170, 172, 174, 176, 181, 182, 183, 189, 190, 191, 193, 195, 196, 197, 202, 204, 205, 206, 207, 208, 209, 212, 215, 217, 218, 219, 220, 222, 226, 227, 228, 229, 230, 236, 238, 239, 240, 241, 242, 244, 245, 247]
def split : Second.Split 15 := ⟨12,12,15,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-19),.south⟩
def schedule := 0x1001101200000100000000100000000000000000100000100200300400500000000000000000100200300000100000000000000100000100200000100200000000000000000000100000100200300400000000000100000100000000000100200300400500000000000100200300400000100000100000100000000000100200000000000100000000100000000100200000100000000100000100200000100000000100200300400500000100000100000000100200000100200300400500600700000100200000000000100000000000100200300400500000000000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 105, 106, 112, 113, 114, 116, 117, 118, 121, 129, 132, 133, 135, 137, 143, 144, 146, 149, 151, 152, 154, 157, 158, 160, 161, 163, 164, 165, 168, 169, 170, 172, 174, 176, 181, 182, 183, 189, 190, 191, 193, 195, 196, 197, 202, 204, 205, 206, 207, 208, 209, 212, 215, 217, 218, 219, 220, 222, 226, 227, 228, 229, 230, 236, 238, 239, 240, 241, 242, 244, 245, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=250) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 105, 106, 112, 113, 114, 116, 117, 118, 121, 129, 132, 133, 135, 137, 143, 144, 146, 149, 151, 152, 154, 157, 158, 160, 161, 163, 164, 165, 168, 169, 170, 172, 174, 176, 181, 182, 183, 189, 190, 191, 193, 195, 196, 197, 202, 204, 205, 206, 207, 208, 209, 212, 215, 217, 218, 219, 220, 222, 226, 227, 228, 229, 230, 236, 238, 239, 240, 241, 242, 244, 245, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 6287 (start 17) gridRef17x016 := runRef17x016

theorem grid : Lift.gate 251 13 17 frame split 58031
    (Carrier.stop 251 schedule gridRef17x016) = true := by decide +kernel

theorem entered : Lift.Entry rule 58031 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,35,37⟩ 250 17 58031
    (Carrier.stop 251 schedule gridRef17x016) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58031 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58031 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [15, 32, 49, 66, 83, 99, 100, 102, 104, 105, 106, 112, 113, 114, 116, 117, 118, 121, 129, 132, 133, 135, 137, 143, 144, 146, 149, 151, 152, 154, 157, 158, 160, 161, 163, 164, 165, 168, 169, 170, 172, 174, 176, 181, 182, 183, 189, 190, 191, 193, 195, 196, 197, 202, 204, 205, 206, 207, 208, 209, 212, 215, 217, 218, 219, 220, 222, 226, 227, 228, 229, 230, 236, 238, 239, 240, 241, 242, 244, 245, 247]

theorem transferred : RawEntry witness split 58031 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58031 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58031 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=58031) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58031+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=58031) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58031 frame ∧
      Highway (fun i => orbit v (58031+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x016
