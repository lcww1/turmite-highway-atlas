import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x191 203 0xe00f01001100000100000000000100200300400500000100000000000000100200000000000000000000000100000000100200000100200000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 13209
#last_grid gridRef15x191 runRef15x191

namespace Ref15x191
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 168, 171, 172, 174, 175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 188, 194, 195, 196, 198]
def split : Second.Split 13 := ⟨9,10,4,1,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01001100000100000000000100200300400500000100000000000000100200000000000000000000000100000000100200000100200000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 168, 171, 172, 174, 175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 188, 194, 195, 196, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 168, 171, 172, 174, 175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 188, 194, 195, 196, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 13209 (start 19) gridRef15x191 := runRef15x191

theorem grid : Lift.gate 203 17 19 frame split 98895
    (Carrier.stop 203 schedule gridRef15x191) = true := by decide +kernel

theorem entered : Lift.Entry rule 98895 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,43,54⟩ 202 19 98895
    (Carrier.stop 203 schedule gridRef15x191) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98895 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98895 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 168, 171, 172, 174, 175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 188, 194, 195, 196, 198]

theorem transferred : RawEntry witness split 98895 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98895 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98895 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98895) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98895+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98895) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98895 frame ∧
      Highway (fun i => orbit v (98895+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x191
