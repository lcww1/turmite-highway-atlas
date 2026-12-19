import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x788 220 0xe00f00000100000000000000100000000000000000100000100000000100000100000100000100200300000000100000000000100000000100000000000000100000100200300000000000000100000000000000100000000000000100000100200000100000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 15175
#last_grid gridRef15x788 runRef15x788

namespace Ref15x788
def rule := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 190, 191, 195, 197, 199, 201, 202, 204, 206, 207, 208, 209, 210, 212, 213, 214, 215, 217]
def split : Second.Split 13 := ⟨4,8,4,6,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000100000000000000100000000000000000100000100000000100000100000100000100200300000000100000000000100000000100000000000000100000100200300000000000000100000000000000100000000000000100000100200000100000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 190, 191, 195, 197, 199, 201, 202, 204, 206, 207, 208, 209, 210, 212, 213, 214, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=219) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 190, 191, 195, 197, 199, 201, 202, 204, 206, 207, 208, 209, 210, 212, 213, 214, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 15175 (start 18) gridRef15x788 := runRef15x788

theorem grid : Lift.gate 220 13 18 frame split 91263
    (Carrier.stop 220 schedule gridRef15x788) = true := by decide +kernel

theorem entered : Lift.Entry rule 91263 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,43,42⟩ 219 18 91263
    (Carrier.stop 220 schedule gridRef15x788) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91263 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91263 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 190, 191, 195, 197, 199, 201, 202, 204, 206, 207, 208, 209, 210, 212, 213, 214, 215, 217]

theorem transferred : RawEntry witness split 91263 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91263 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91263 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=91263) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91263+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=91263) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91263 frame ∧
      Highway (fun i => orbit v (91263+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x788
