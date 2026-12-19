import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x592 221 0xe00f00000000100200000100200000000000100000100000000000000100000100200000100000000100200000100000000100000000000100000100200300400500000100000000100000100200000100000000100000100200000000100200300000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 9805
#last_grid gridRef15x592 runRef15x592

namespace Ref15x592
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 159, 160, 163, 165, 166, 168, 171, 173, 174, 176, 182, 184, 185, 186, 188, 189, 191, 194, 195, 197, 200, 202, 203, 204, 205, 207, 209, 210, 211, 214, 217, 218]
def split : Second.Split 13 := ⟨3,6,4,7,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xe00f00000000100200000100200000000000100000100000000000000100000100200000100000000100200000100000000100000000000100000100200300400500000100000000100000100200000100000000100000100200000000100200300000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 159, 160, 163, 165, 166, 168, 171, 173, 174, 176, 182, 184, 185, 186, 188, 189, 191, 194, 195, 197, 200, 202, 203, 204, 205, 207, 209, 210, 211, 214, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 159, 160, 163, 165, 166, 168, 171, 173, 174, 176, 182, 184, 185, 186, 188, 189, 191, 194, 195, 197, 200, 202, 203, 204, 205, 207, 209, 210, 211, 214, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 9805 (start 18) gridRef15x592 := runRef15x592

theorem grid : Lift.gate 221 13 18 frame split 80391
    (Carrier.stop 221 schedule gridRef15x592) = true := by decide +kernel

theorem entered : Lift.Entry rule 80391 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,39,48⟩ 220 18 80391
    (Carrier.stop 221 schedule gridRef15x592) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80391 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80391 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 159, 160, 163, 165, 166, 168, 171, 173, 174, 176, 182, 184, 185, 186, 188, 189, 191, 194, 195, 197, 200, 202, 203, 204, 205, 207, 209, 210, 211, 214, 217, 218]

theorem transferred : RawEntry witness split 80391 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80391 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80391 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80391) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80391+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80391) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80391 frame ∧
      Highway (fun i => orbit v (80391+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x592
