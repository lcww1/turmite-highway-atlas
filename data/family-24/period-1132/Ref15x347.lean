import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x347 234 0xe00000000100000000000000000000100200300000000000000100200000100200300400500000100000000100200000000100000000000000000000100000100200000000000100000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 9953
#last_grid gridRef15x347 runRef15x347

namespace Ref15x347
def rule := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208, 214, 217, 218, 219, 220, 224, 225, 226, 227, 228, 229, 231, 232]
def split : Second.Split 13 := ⟨8,11,2,2,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000000100000000000000000000100200300000000000000100200000100200300400500000100000000100200000000100000000000000000000100000100200000000000100000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208, 214, 217, 218, 219, 220, 224, 225, 226, 227, 228, 229, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208, 214, 217, 218, 219, 220, 224, 225, 226, 227, 228, 229, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 9953 (start 17) gridRef15x347 := runRef15x347

theorem grid : Lift.gate 234 20 17 frame split 73343
    (Carrier.stop 234 schedule gridRef15x347) = true := by decide +kernel

theorem entered : Lift.Entry rule 73343 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,34,43⟩ 233 17 73343
    (Carrier.stop 234 schedule gridRef15x347) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73343 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73343 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208, 214, 217, 218, 219, 220, 224, 225, 226, 227, 228, 229, 231, 232]

theorem transferred : RawEntry witness split 73343 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73343 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73343 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73343) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73343+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73343) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73343 frame ∧
      Highway (fun i => orbit v (73343+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x347
