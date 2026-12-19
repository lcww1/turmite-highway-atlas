import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x779 227 0xe00000000000100200300000100000100200300000000000000100200300400500600700800900a00000000100000100000000100000100000000100200000100000100000000100200300000000100000100000000000000000000100000000100200300000000100000000100000000100200300000000100000000000000100000100000000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 8924
#last_grid gridRef15x779 runRef15x779

namespace Ref15x779
def rule := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 152, 153, 155, 156, 158, 159, 163, 164, 166, 167, 168, 169, 170, 171, 173, 175, 176, 180, 181, 183, 185, 188, 189, 191, 193, 194, 196, 198, 199, 210, 211, 212, 213, 217, 219, 223, 224, 225]
def split : Second.Split 13 := ⟨4,7,9,6,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00000000000100200300000100000100200300000000000000100200300400500600700800900a00000000100000100000000100000100000000100200000100000100000000100200300000000100000100000000000000000000100000000100200300000000100000000100000000100200300000000100000000000000100000100000000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 152, 153, 155, 156, 158, 159, 163, 164, 166, 167, 168, 169, 170, 171, 173, 175, 176, 180, 181, 183, 185, 188, 189, 191, 193, 194, 196, 198, 199, 210, 211, 212, 213, 217, 219, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 152, 153, 155, 156, 158, 159, 163, 164, 166, 167, 168, 169, 170, 171, 173, 175, 176, 180, 181, 183, 185, 188, 189, 191, 193, 194, 196, 198, 199, 210, 211, 212, 213, 217, 219, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 8924 (start 16) gridRef15x779 := runRef15x779

theorem grid : Lift.gate 227 13 16 frame split 62741
    (Carrier.stop 227 schedule gridRef15x779) = true := by decide +kernel

theorem entered : Lift.Entry rule 62741 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,39,35⟩ 226 16 62741
    (Carrier.stop 227 schedule gridRef15x779) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62741 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62741 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 152, 153, 155, 156, 158, 159, 163, 164, 166, 167, 168, 169, 170, 171, 173, 175, 176, 180, 181, 183, 185, 188, 189, 191, 193, 194, 196, 198, 199, 210, 211, 212, 213, 217, 219, 223, 224, 225]

theorem transferred : RawEntry witness split 62741 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62741 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62741 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62741) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62741+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62741) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62741 frame ∧
      Highway (fun i => orbit v (62741+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x779
