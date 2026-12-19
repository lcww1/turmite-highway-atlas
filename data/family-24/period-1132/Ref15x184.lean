import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x184 213 0xe00f00000000100000100200300400500600700000000100200000100200300400500000100200000100000000100200000000100000000100000100200300400000000000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 10165
#last_grid gridRef15x184 runRef15x184

namespace Ref15x184
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 183, 184, 186, 189, 195, 198, 199, 207, 209, 210]
def split : Second.Split 13 := ⟨1,1,2,9,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xe00f00000000100000100200300400500600700000000100200000100200300400500000100200000100000000100200000000100000000100000100200300400000000000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 183, 184, 186, 189, 195, 198, 199, 207, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 183, 184, 186, 189, 195, 198, 199, 207, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 10165 (start 19) gridRef15x184 := runRef15x184

theorem grid : Lift.gate 213 16 19 frame split 74043
    (Carrier.stop 213 schedule gridRef15x184) = true := by decide +kernel

theorem entered : Lift.Entry rule 74043 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,37,44⟩ 212 19 74043
    (Carrier.stop 213 schedule gridRef15x184) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74043 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74043 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 168, 169, 174, 176, 177, 179, 180, 183, 184, 186, 189, 195, 198, 199, 207, 209, 210]

theorem transferred : RawEntry witness split 74043 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74043 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74043 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74043) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74043+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74043) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74043 frame ∧
      Highway (fun i => orbit v (74043+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x184
