import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x282 221 0xe00f01000000000100200300000000100200300400000000100200300000000100000100000100200300400000100000100200000000100000000000100000100000000000100000000100000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 6135
#last_grid gridRef15x282 runRef15x282

namespace Ref15x282
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 172, 173, 175, 176, 177, 179, 181, 182, 183, 185, 186, 189, 191, 196, 198, 200, 201, 205, 206, 211, 212, 216, 217]
def split : Second.Split 13 := ⟨1,8,2,9,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01000000000100200300000000100200300400000000100200300000000100000100000100200300400000100000100200000000100000000000100000100000000000100000000100000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 172, 173, 175, 176, 177, 179, 181, 182, 183, 185, 186, 189, 191, 196, 198, 200, 201, 205, 206, 211, 212, 216, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 172, 173, 175, 176, 177, 179, 181, 182, 183, 185, 186, 189, 191, 196, 198, 200, 201, 205, 206, 211, 212, 216, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 6135 (start 17) gridRef15x282 := runRef15x282

theorem grid : Lift.gate 221 17 17 frame split 54351
    (Carrier.stop 221 schedule gridRef15x282) = true := by decide +kernel

theorem entered : Lift.Entry rule 54351 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,32,40⟩ 220 17 54351
    (Carrier.stop 221 schedule gridRef15x282) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54351 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54351 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 172, 173, 175, 176, 177, 179, 181, 182, 183, 185, 186, 189, 191, 196, 198, 200, 201, 205, 206, 211, 212, 216, 217]

theorem transferred : RawEntry witness split 54351 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54351 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54351 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54351) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54351+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54351) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54351 frame ∧
      Highway (fun i => orbit v (54351+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x282
