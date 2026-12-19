import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x674 225 0xe00f01001100000000000100200300400000100000100000000000100200300000000000100200300400000000100000100000000000000000100200000100000100000100000100000100200000000100000100200000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7853
#last_grid gridRef15x674 runRef15x674

namespace Ref15x674
def rule := Lift.literal 224 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 213, 218, 219, 220]
def split : Second.Split 13 := ⟨4,0,2,6,11,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01001100000000000100200300400000100000100000000000100200300000000000100200300400000000100000100000000000000000100200000100000100000100000100000100200000000100000100200000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 213, 218, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 213, 218, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 7853 (start 17) gridRef15x674 := runRef15x674

theorem grid : Lift.gate 225 18 17 frame split 63599
    (Carrier.stop 225 schedule gridRef15x674) = true := by decide +kernel

theorem entered : Lift.Entry rule 63599 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,31,41⟩ 224 17 63599
    (Carrier.stop 225 schedule gridRef15x674) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63599 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63599 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 213, 218, 219, 220]

theorem transferred : RawEntry witness split 63599 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63599 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63599 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63599) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63599+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63599) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63599 frame ∧
      Highway (fun i => orbit v (63599+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x674
