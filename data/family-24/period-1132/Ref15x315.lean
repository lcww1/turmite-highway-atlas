import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x315 223 0xe00000100200000000100200000100000100200300400500000000000100200300000000000000000000000000000000000000000000100000100000000000100000000000100000100200000100200300400500000000000100000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 9516
#last_grid gridRef15x315 runRef15x315

namespace Ref15x315
def rule := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 172, 175, 177, 178, 179, 181, 182, 183, 185, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 212, 214, 217, 218, 221]
def split : Second.Split 13 := ⟨9,1,6,1,10,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00000100200000000100200000100000100200300400500000000000100200300000000000000000000000000000000000000000000100000100000000000100000000000100000100200000100200300400500000000000100000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 172, 175, 177, 178, 179, 181, 182, 183, 185, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 212, 214, 217, 218, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 172, 175, 177, 178, 179, 181, 182, 183, 185, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 212, 214, 217, 218, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 9516 (start 21) gridRef15x315 := runRef15x315

theorem grid : Lift.gate 223 13 21 frame split 66237
    (Carrier.stop 223 schedule gridRef15x315) = true := by decide +kernel

theorem entered : Lift.Entry rule 66237 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,40,34⟩ 222 21 66237
    (Carrier.stop 223 schedule gridRef15x315) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66237 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66237 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 172, 175, 177, 178, 179, 181, 182, 183, 185, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 212, 214, 217, 218, 221]

theorem transferred : RawEntry witness split 66237 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66237 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66237 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66237) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66237+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66237) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66237 frame ∧
      Highway (fun i => orbit v (66237+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x315
