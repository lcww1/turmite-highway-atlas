import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x851 225 0xe00f01001100000000100000000000100200300000100000000100200000000100200300000000000000000100200300000100200300400000000000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7929
#last_grid gridRef15x851 runRef15x851

namespace Ref15x851
def rule := Lift.literal 224 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 186, 187, 192, 196, 197, 198, 199, 200, 204, 205, 208, 209, 211, 215, 216, 217, 219, 220]
def split : Second.Split 13 := ⟨5,11,2,5,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01001100000000100000000000100200300000100000000100200000000100200300000000000000000100200300000100200300400000000000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 186, 187, 192, 196, 197, 198, 199, 200, 204, 205, 208, 209, 211, 215, 216, 217, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 186, 187, 192, 196, 197, 198, 199, 200, 204, 205, 208, 209, 211, 215, 216, 217, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 7929 (start 17) gridRef15x851 := runRef15x851

theorem grid : Lift.gate 225 17 17 frame split 62323
    (Carrier.stop 225 schedule gridRef15x851) = true := by decide +kernel

theorem entered : Lift.Entry rule 62323 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,33,40⟩ 224 17 62323
    (Carrier.stop 225 schedule gridRef15x851) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62323 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62323 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 186, 187, 192, 196, 197, 198, 199, 200, 204, 205, 208, 209, 211, 215, 216, 217, 219, 220]

theorem transferred : RawEntry witness split 62323 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62323 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62323 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62323) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62323+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62323) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62323 frame ∧
      Highway (fun i => orbit v (62323+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x851
