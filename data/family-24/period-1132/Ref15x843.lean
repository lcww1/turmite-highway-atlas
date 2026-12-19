import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x843 239 0xe00f01001101201300000000100000000000000000000100200000100200000000100200000100200300000000100200000000000100200300000000000000000000100000000100200300400500000100200300000100200300400000100200300400000100200300000100200300000100000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 16461
#last_grid gridRef15x843 runRef15x843

namespace Ref15x843
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 206, 209, 210, 214, 217, 218, 221, 224, 225, 226, 227, 228, 229, 231, 232]
def split : Second.Split 13 := ⟨5,0,3,5,11,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xe00f01001101201300000000100000000000000000000100200000100200000000100200000100200300000000100200000000000100200300000000000000000000100000000100200300400500000100200300000100200300400000100200300400000100200300000100200300000100000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 206, 209, 210, 214, 217, 218, 221, 224, 225, 226, 227, 228, 229, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 206, 209, 210, 214, 217, 218, 221, 224, 225, 226, 227, 228, 229, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 16461 (start 21) gridRef15x843 := runRef15x843

theorem grid : Lift.gate 239 13 21 frame split 107835
    (Carrier.stop 239 schedule gridRef15x843) = true := by decide +kernel

theorem entered : Lift.Entry rule 107835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,40,47⟩ 238 21 107835
    (Carrier.stop 239 schedule gridRef15x843) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 107835 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 107835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 206, 209, 210, 214, 217, 218, 221, 224, 225, 226, 227, 228, 229, 231, 232]

theorem transferred : RawEntry witness split 107835 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 107835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 107835 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=107835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (107835+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=107835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 107835 frame ∧
      Highway (fun i => orbit v (107835+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x843
