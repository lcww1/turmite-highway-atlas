import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x392 170 0xe00f01000000000100000000000100000100200300400000100000000100200300000100000100000100200000000100200300400500600000100200000100000100000100000000100000100200000000100000100000100000000000000000000000000100000000100200000000100000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 3084
#last_grid gridRef15x392 runRef15x392

namespace Ref15x392
def rule := Lift.literal 169 [13, 28, 43, 58, 73, 89, 90, 92, 94, 96, 97, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 116, 117, 120, 122, 123, 125, 127, 129, 132, 139, 140, 143, 145, 147, 151, 152, 154, 159, 161, 162, 163, 165, 166]
def split : Second.Split 13 := ⟨2,4,0,8,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-2),.west⟩
def schedule := 0xe00f01000000000100000000000100000100200300400000100000000100200300000100000100000100200000000100200300400500600000100200000100000100000100000000100000100200000000100000100000100000000000000000000000000100000000100200000000100000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[13, 28, 43, 58, 73, 89, 90, 92, 94, 96, 97, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 116, 117, 120, 122, 123, 125, 127, 129, 132, 139, 140, 143, 145, 147, 151, 152, 154, 159, 161, 162, 163, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=169) (rs:=[13, 28, 43, 58, 73, 89, 90, 92, 94, 96, 97, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 116, 117, 120, 122, 123, 125, 127, 129, 132, 139, 140, 143, 145, 147, 151, 152, 154, 159, 161, 162, 163, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3084 (start 19) gridRef15x392 := runRef15x392

theorem grid : Lift.gate 170 31 19 frame split 34844
    (Carrier.stop 170 schedule gridRef15x392) = true := by decide +kernel

theorem entered : Lift.Entry rule 34844 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,28,37⟩ 169 19 34844
    (Carrier.stop 170 schedule gridRef15x392) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34844 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34844 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [13, 28, 43, 58, 73, 89, 90, 92, 94, 96, 97, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 116, 117, 120, 122, 123, 125, 127, 129, 132, 139, 140, 143, 145, 147, 151, 152, 154, 159, 161, 162, 163, 165, 166]

theorem transferred : RawEntry witness split 34844 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34844 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34844 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=34844) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34844+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=34844) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34844 frame ∧
      Highway (fun i => orbit v (34844+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x392
