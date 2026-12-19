import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x802 196 0xe00f00000000000000000100000000000100200300400000000100000100200300400500000100000000100200300000100200000000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 6879
#last_grid gridRef15x802 runRef15x802

namespace Ref15x802
def rule := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 161, 164, 168, 169, 171, 177, 179, 180, 185, 186, 187, 189, 190, 191, 192, 193]
def split : Second.Split 13 := ⟨4,9,4,6,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000000000000000100000000000100200300400000000100000100200300400500000100000000100200300000100200000000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 161, 164, 168, 169, 171, 177, 179, 180, 185, 186, 187, 189, 190, 191, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 161, 164, 168, 169, 171, 177, 179, 180, 185, 186, 187, 189, 190, 191, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 6879 (start 15) gridRef15x802 := runRef15x802

theorem grid : Lift.gate 196 13 15 frame split 52711
    (Carrier.stop 196 schedule gridRef15x802) = true := by decide +kernel

theorem entered : Lift.Entry rule 52711 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,34,36⟩ 195 15 52711
    (Carrier.stop 196 schedule gridRef15x802) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52711 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52711 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 161, 164, 168, 169, 171, 177, 179, 180, 185, 186, 187, 189, 190, 191, 192, 193]

theorem transferred : RawEntry witness split 52711 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52711 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52711 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52711) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52711+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52711) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52711 frame ∧
      Highway (fun i => orbit v (52711+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x802
