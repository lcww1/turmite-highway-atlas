import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x466 206 0xe00000000100200300400500600700000100000000000000000000100000100000000000000000100200300400500000100200000100000100200000100000000100000000100000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 5729
#last_grid gridRef15x466 runRef15x466

namespace Ref15x466
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 188, 189, 190, 191, 192, 193, 195, 203, 204]
def split : Second.Split 13 := ⟨2,9,4,8,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000100200300400500600700000100000000000000000000100000100000000000000000100200300400500000100200000100000100200000100000000100000000100000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 188, 189, 190, 191, 192, 193, 195, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 188, 189, 190, 191, 192, 193, 195, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 5729 (start 16) gridRef15x466 := runRef15x466

theorem grid : Lift.gate 206 13 16 frame split 42823
    (Carrier.stop 206 schedule gridRef15x466) = true := by decide +kernel

theorem entered : Lift.Entry rule 42823 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,33,33⟩ 205 16 42823
    (Carrier.stop 206 schedule gridRef15x466) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42823 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42823 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 188, 189, 190, 191, 192, 193, 195, 203, 204]

theorem transferred : RawEntry witness split 42823 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42823 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42823 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42823) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42823+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42823) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42823 frame ∧
      Highway (fun i => orbit v (42823+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x466
