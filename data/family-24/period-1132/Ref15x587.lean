import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x587 172 0xe00f00000000100200300000100000000100200000100000100000000100200300000100000000100000000000100200000100000100200300400500600000000000100000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 3148
#last_grid gridRef15x587 runRef15x587

namespace Ref15x587
def rule := Lift.literal 171 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 128, 129, 130, 137, 139, 142, 143, 144, 146, 147, 149, 153, 154, 156, 158, 161, 162, 164, 168, 169]
def split : Second.Split 13 := ⟨3,5,13,7,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00f00000000100200300000100000000100200000100000100000000100200300000100000000100000000000100200000100000100200300400500600000000000100000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 128, 129, 130, 137, 139, 142, 143, 144, 146, 147, 149, 153, 154, 156, 158, 161, 162, 164, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=171) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 128, 129, 130, 137, 139, 142, 143, 144, 146, 147, 149, 153, 154, 156, 158, 161, 162, 164, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 3148 (start 13) gridRef15x587 := runRef15x587

theorem grid : Lift.gate 172 13 13 frame split 26093
    (Carrier.stop 172 schedule gridRef15x587) = true := by decide +kernel

theorem entered : Lift.Entry rule 26093 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,25,25⟩ 171 13 26093
    (Carrier.stop 172 schedule gridRef15x587) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26093 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26093 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 128, 129, 130, 137, 139, 142, 143, 144, 146, 147, 149, 153, 154, 156, 158, 161, 162, 164, 168, 169]

theorem transferred : RawEntry witness split 26093 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26093 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26093 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26093) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26093+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26093) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26093 frame ∧
      Highway (fun i => orbit v (26093+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x587
