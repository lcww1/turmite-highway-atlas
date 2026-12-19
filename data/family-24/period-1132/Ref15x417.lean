import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x417 225 0xe00000000100200300400500000000000100000100000100200000000000000100200000100200000100200000000000100200000100200300000100200300400500000100200000100000100200300400000000000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 8907
#last_grid gridRef15x417 runRef15x417

namespace Ref15x417
def rule := Lift.literal 224 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 186, 190, 193, 194, 195, 198, 201, 204, 205, 206, 207, 210, 212, 214, 215, 216, 222, 223]
def split : Second.Split 13 := ⟨8,6,2,2,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000000100200300400500000000000100000100000100200000000000000100200000100200000100200000000000100200000100200300000100200300400500000100200000100000100200300400000000000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 186, 190, 193, 194, 195, 198, 201, 204, 205, 206, 207, 210, 212, 214, 215, 216, 222, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 186, 190, 193, 194, 195, 198, 201, 204, 205, 206, 207, 210, 212, 214, 215, 216, 222, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 8907 (start 17) gridRef15x417 := runRef15x417

theorem grid : Lift.gate 225 21 17 frame split 70623
    (Carrier.stop 225 schedule gridRef15x417) = true := by decide +kernel

theorem entered : Lift.Entry rule 70623 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,36,44⟩ 224 17 70623
    (Carrier.stop 225 schedule gridRef15x417) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70623 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70623 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 186, 190, 193, 194, 195, 198, 201, 204, 205, 206, 207, 210, 212, 214, 215, 216, 222, 223]

theorem transferred : RawEntry witness split 70623 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70623 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70623 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70623) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70623+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70623) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70623 frame ∧
      Highway (fun i => orbit v (70623+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x417
