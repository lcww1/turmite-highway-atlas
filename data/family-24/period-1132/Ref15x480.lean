import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x480 224 0xe00000000100000000100000100200000100200000100200300000000100000100000100000000000100200300000000100200300000100200300000000100200300000000000000100200000100200300000100200000000100000000000100000000100000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 16547
#last_grid gridRef15x480 runRef15x480

namespace Ref15x480
def rule := Lift.literal 223 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 161, 162, 163, 165, 166, 169, 173, 176, 177, 178, 179, 183, 184, 188, 192, 193, 197, 198, 199, 201, 203, 205, 206, 210, 213, 216, 218, 219, 221, 222]
def split : Second.Split 13 := ⟨2,10,4,8,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xe00000000100000000100000100200000100200000100200300000000100000100000100000000000100200300000000100200300000100200300000000100200300000000000000100200000100200300000100200000000100000000000100000000100000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 161, 162, 163, 165, 166, 169, 173, 176, 177, 178, 179, 183, 184, 188, 192, 193, 197, 198, 199, 201, 203, 205, 206, 210, 213, 216, 218, 219, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=223) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 161, 162, 163, 165, 166, 169, 173, 176, 177, 178, 179, 183, 184, 188, 192, 193, 197, 198, 199, 201, 203, 205, 206, 210, 213, 216, 218, 219, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 16547 (start 19) gridRef15x480 := runRef15x480

theorem grid : Lift.gate 224 15 19 frame split 117127
    (Carrier.stop 224 schedule gridRef15x480) = true := by decide +kernel

theorem entered : Lift.Entry rule 117127 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,52,57⟩ 223 19 117127
    (Carrier.stop 224 schedule gridRef15x480) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 117127 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 117127 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 161, 162, 163, 165, 166, 169, 173, 176, 177, 178, 179, 183, 184, 188, 192, 193, 197, 198, 199, 201, 203, 205, 206, 210, 213, 216, 218, 219, 221, 222]

theorem transferred : RawEntry witness split 117127 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 117127 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 117127 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=117127) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (117127+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=117127) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 117127 frame ∧
      Highway (fun i => orbit v (117127+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x480
