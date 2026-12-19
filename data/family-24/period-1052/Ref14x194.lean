import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x194 181 0xd00e00f00000000100000100000000000100200300400500600000100200000100000000000100000000000100200000100000100000000100200300000000100200300400000100200000100200300400000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 27 "" 16384 9387
#last_grid gridRef14x194 runRef14x194

namespace Ref14x194
def rule := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 131, 134, 139, 140, 144, 145, 147, 149, 152, 153, 154, 156, 157, 158, 160, 163, 170, 171, 172, 174, 176, 177]
def split : Second.Split 12 := ⟨8,7,0,1,3,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0xd00e00f00000000100000100000000000100200300400500600000100200000100000000000100000000000100200000100000100000000100200300000000100200300400000100200000100200300400000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 131, 134, 139, 140, 144, 145, 147, 149, 152, 153, 154, 156, 157, 158, 160, 163, 170, 171, 172, 174, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 131, 134, 139, 140, 144, 145, 147, 149, 152, 153, 154, 156, 157, 158, 160, 163, 170, 171, 172, 174, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 9387 (start 27) gridRef14x194 := runRef14x194

theorem grid : Lift.gate 181 21 27 frame split 70131
    (Carrier.stop 181 schedule gridRef14x194) = true := by decide +kernel

theorem entered : Lift.Entry rule 70131 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-18,41,47⟩ 180 27 70131
    (Carrier.stop 181 schedule gridRef14x194) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70131 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70131 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 131, 134, 139, 140, 144, 145, 147, 149, 152, 153, 154, 156, 157, 158, 160, 163, 170, 171, 172, 174, 176, 177]

theorem transferred : RawEntry witness split 70131 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70131 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70131 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=70131) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70131+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=70131) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70131 frame ∧
      Highway (fun i => orbit v (70131+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x194
