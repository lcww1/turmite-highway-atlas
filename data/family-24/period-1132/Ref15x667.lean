import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x667 172 0xe00000000100000000100200300000000000000100200300400500600000000000100200300400500000100000000100000000000000100000000100000100200300000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 4031
#last_grid gridRef15x667 runRef15x667

namespace Ref15x667
def rule := Lift.literal 171 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 133, 134, 136, 137, 138, 139, 141, 142, 144, 150, 151, 152, 159, 160, 161, 162, 166, 167, 169, 170]
def split : Second.Split 13 := ⟨7,0,4,3,11,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xe00000000100000000100200300000000000000100200300400500600000000000100200300400500000100000000100000000000000100000000100000100200300000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 133, 134, 136, 137, 138, 139, 141, 142, 144, 150, 151, 152, 159, 160, 161, 162, 166, 167, 169, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=171) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 133, 134, 136, 137, 138, 139, 141, 142, 144, 150, 151, 152, 159, 160, 161, 162, 166, 167, 169, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 4031 (start 14) gridRef15x667 := runRef15x667

theorem grid : Lift.gate 172 17 14 frame split 35431
    (Carrier.stop 172 schedule gridRef15x667) = true := by decide +kernel

theorem entered : Lift.Entry rule 35431 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-20,29,35⟩ 171 14 35431
    (Carrier.stop 172 schedule gridRef15x667) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35431 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35431 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 133, 134, 136, 137, 138, 139, 141, 142, 144, 150, 151, 152, 159, 160, 161, 162, 166, 167, 169, 170]

theorem transferred : RawEntry witness split 35431 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35431 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35431 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35431) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35431+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35431) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35431 frame ∧
      Highway (fun i => orbit v (35431+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x667
