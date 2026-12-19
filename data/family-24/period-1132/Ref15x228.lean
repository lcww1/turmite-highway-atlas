import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x228 187 0xe00f01001101201300000100200300000100200300400500600700800900a00000000000100200300000100000100200300000000100200300000100000000100000100200300000100000000000100000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 4232
#last_grid gridRef15x228 runRef15x228

namespace Ref15x228
def rule := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 157, 159, 163, 164, 165, 176, 180]
def split : Second.Split 13 := ⟨9,7,9,1,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00f01001101201300000100200300000100200300400500600700800900a00000000000100200300000100000100200300000000100200300000100000000100000100200300000100000000000100000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 157, 159, 163, 164, 165, 176, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 157, 159, 163, 164, 165, 176, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 4232 (start 16) gridRef15x228 := runRef15x228

theorem grid : Lift.gate 187 13 16 frame split 36893
    (Carrier.stop 187 schedule gridRef15x228) = true := by decide +kernel

theorem entered : Lift.Entry rule 36893 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,35,30⟩ 186 16 36893
    (Carrier.stop 187 schedule gridRef15x228) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36893 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36893 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 157, 159, 163, 164, 165, 176, 180]

theorem transferred : RawEntry witness split 36893 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36893 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36893 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36893) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36893+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36893) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36893 frame ∧
      Highway (fun i => orbit v (36893+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x228
