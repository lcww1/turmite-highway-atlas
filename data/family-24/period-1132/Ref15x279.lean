import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x279 249 0xe00f01001100000000000000100200300400500000000100000100200300000100200300000000100000000000100200000100000000000000000100200300400500600700000100200300000000100200300000000000000000000000000000100200000100000000100000000100000100200300400000000000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 17913
#last_grid gridRef15x279 runRef15x279

namespace Ref15x279
def rule := Lift.literal 248 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193, 197, 198, 202, 210, 211, 212, 213, 214, 216, 219, 220, 221, 223, 224, 228, 232, 234, 235, 241, 242, 243, 244]
def split : Second.Split 13 := ⟨1,7,13,9,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xe00f01001100000000000000100200300400500000000100000100200300000100200300000000100000000000100200000100000000000000000100200300400500600700000100200300000000100200300000000000000000000000000000100200000100000000100000000100000100200300400000000000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 249 schedule :=
  Lift.checked (k:=248) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193, 197, 198, 202, 210, 211, 212, 213, 214, 216, 219, 220, 221, 223, 224, 228, 232, 234, 235, 241, 242, 243, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=248) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193, 197, 198, 202, 210, 211, 212, 213, 214, 216, 219, 220, 221, 223, 224, 228, 232, 234, 235, 241, 242, 243, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 249 schedule 17913 (start 22) gridRef15x279 := runRef15x279

theorem grid : Lift.gate 249 17 22 frame split 110147
    (Carrier.stop 249 schedule gridRef15x279) = true := by decide +kernel

theorem entered : Lift.Entry rule 110147 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-18,43,47⟩ 248 22 110147
    (Carrier.stop 249 schedule gridRef15x279) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110147 ≤ 248 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110147 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193, 197, 198, 202, 210, 211, 212, 213, 214, 216, 219, 220, 221, 223, 224, 228, 232, 234, 235, 241, 242, 243, 244]

theorem transferred : RawEntry witness split 110147 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110147 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110147 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=110147) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110147+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=110147) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 248 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110147 frame ∧
      Highway (fun i => orbit v (110147+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=248) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x279
