import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x260 203 0xd00e00f01000000100000100000100000100200300000000100000000000100000000100200300000100200300400000100000000100200000100200000100000100200300000100000000000100000100000100000100000000100200000000000100200300000100000100000100200000000100200300000000100000000100200000000100200000100000100000100000000100200000000100200300000100000100000000100000100200000100000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 6446
#last_grid gridRef14x260 runRef14x260

namespace Ref14x260
def rule := Lift.literal 202 [12, 26, 40, 54, 68, 81, 82, 83, 84, 86, 89, 91, 92, 94, 96, 100, 101, 104, 105, 107, 109, 111, 114, 115, 118, 119, 121, 122, 126, 127, 130, 132, 134, 138, 139, 140, 143, 144, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 168, 169, 171, 176, 180, 181, 183, 184, 185, 187, 188, 192, 194, 196, 198]
def split : Second.Split 12 := ⟨8,1,12,1,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,8),.west⟩
def schedule := 0xd00e00f01000000100000100000100000100200300000000100000000000100000000100200300000100200300400000100000000100200000100200000100000100200300000100000000000100000100000100000100000000100200000000000100200300000100000100000100200000000100200300000000100000000100200000000100200000100000100000100000000100200000000100200300000100000100000000100000100200000100000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 86, 89, 91, 92, 94, 96, 100, 101, 104, 105, 107, 109, 111, 114, 115, 118, 119, 121, 122, 126, 127, 130, 132, 134, 138, 139, 140, 143, 144, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 168, 169, 171, 176, 180, 181, 183, 184, 185, 187, 188, 192, 194, 196, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=202) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 86, 89, 91, 92, 94, 96, 100, 101, 104, 105, 107, 109, 111, 114, 115, 118, 119, 121, 122, 126, 127, 130, 132, 134, 138, 139, 140, 143, 144, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 168, 169, 171, 176, 180, 181, 183, 184, 185, 187, 188, 192, 194, 196, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 6446 (start 17) gridRef14x260 := runRef14x260

theorem grid : Lift.gate 203 14 17 frame split 53364
    (Carrier.stop 203 schedule gridRef14x260) = true := by decide +kernel

theorem entered : Lift.Entry rule 53364 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-25,38,36⟩ 202 17 53364
    (Carrier.stop 203 schedule gridRef14x260) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53364 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53364 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 84, 86, 89, 91, 92, 94, 96, 100, 101, 104, 105, 107, 109, 111, 114, 115, 118, 119, 121, 122, 126, 127, 130, 132, 134, 138, 139, 140, 143, 144, 146, 148, 150, 152, 153, 154, 156, 160, 162, 165, 168, 169, 171, 176, 180, 181, 183, 184, 185, 187, 188, 192, 194, 196, 198]

theorem transferred : RawEntry witness split 53364 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53364 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53364 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=53364) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53364+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=53364) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53364 frame ∧
      Highway (fun i => orbit v (53364+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x260
