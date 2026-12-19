import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1193 244 0x1001101200000000100200000100200000100200300000000100200300400000000000000000100200300400500000000000000100200300400000000000100000100200300000000000000000000100200000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 15578
#last_grid gridRef17x1193 runRef17x1193

namespace Ref17x1193
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 210, 211, 212, 213, 219, 220, 221, 222, 223, 228, 229, 233, 236, 239, 240]
def split : Second.Split 15 := ⟨5,4,9,7,9,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101200000000100200000100200000100200300000000100200300400000000000000000100200300400500000000000000100200300400000000000100000100200300000000000000000000100200000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 210, 211, 212, 213, 219, 220, 221, 222, 223, 228, 229, 233, 236, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 210, 211, 212, 213, 219, 220, 221, 222, 223, 228, 229, 233, 236, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 15578 (start 20) gridRef17x1193 := runRef17x1193

theorem grid : Lift.gate 244 13 20 frame split 106681
    (Carrier.stop 244 schedule gridRef17x1193) = true := by decide +kernel

theorem entered : Lift.Entry rule 106681 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,40,51⟩ 243 20 106681
    (Carrier.stop 244 schedule gridRef17x1193) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106681 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106681 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 210, 211, 212, 213, 219, 220, 221, 222, 223, 228, 229, 233, 236, 239, 240]

theorem transferred : RawEntry witness split 106681 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106681 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106681 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=106681) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106681+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=106681) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106681 frame ∧
      Highway (fun i => orbit v (106681+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1193
