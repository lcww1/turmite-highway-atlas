import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x478 194 0xe00000100000100200300400000000100000100000000000100200000100000100000000000000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7867
#last_grid gridRef15x478 runRef15x478

namespace Ref15x478
def rule := Lift.literal 193 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 171, 173, 175, 178, 179, 180, 182, 184, 185, 190, 192]
def split : Second.Split 13 := ⟨2,10,2,8,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100000100200300400000000100000100000000000100200000100000100000000000000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 171, 173, 175, 178, 179, 180, 182, 184, 185, 190, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=193) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 171, 173, 175, 178, 179, 180, 182, 184, 185, 190, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 7867 (start 17) gridRef15x478 := runRef15x478

theorem grid : Lift.gate 194 18 17 frame split 67519
    (Carrier.stop 194 schedule gridRef15x478) = true := by decide +kernel

theorem entered : Lift.Entry rule 67519 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,35,43⟩ 193 17 67519
    (Carrier.stop 194 schedule gridRef15x478) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67519 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67519 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 171, 173, 175, 178, 179, 180, 182, 184, 185, 190, 192]

theorem transferred : RawEntry witness split 67519 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67519 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67519 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67519) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67519+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67519) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67519 frame ∧
      Highway (fun i => orbit v (67519+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x478
