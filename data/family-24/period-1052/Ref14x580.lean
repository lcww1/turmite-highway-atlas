import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x580 225 0xd00e00000100000100000000100000000000100200300000100200300000100000100200000100200000000000100000100000000100000000100000100200000000000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 16519
#last_grid gridRef14x580 runRef14x580

namespace Ref14x580
def rule := Lift.literal 224 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 181, 182, 185, 187, 188, 190, 191, 193, 195, 196, 197, 200, 203, 205, 209, 213, 214, 215, 217, 218, 220, 222]
def split : Second.Split 12 := ⟨4,0,8,5,10,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-23),.south⟩
def schedule := 0xd00e00000100000100000000100000000000100200300000100200300000100000100200000100200000000000100000100000000100000000100000100200000000000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 181, 182, 185, 187, 188, 190, 191, 193, 195, 196, 197, 200, 203, 205, 209, 213, 214, 215, 217, 218, 220, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=224) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 181, 182, 185, 187, 188, 190, 191, 193, 195, 196, 197, 200, 203, 205, 209, 213, 214, 215, 217, 218, 220, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 16519 (start 22) gridRef14x580 := runRef14x580

theorem grid : Lift.gate 225 16 22 frame split 119067
    (Carrier.stop 225 schedule gridRef14x580) = true := by decide +kernel

theorem entered : Lift.Entry rule 119067 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-27,46,53⟩ 224 22 119067
    (Carrier.stop 225 schedule gridRef14x580) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119067 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119067 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 181, 182, 185, 187, 188, 190, 191, 193, 195, 196, 197, 200, 203, 205, 209, 213, 214, 215, 217, 218, 220, 222]

theorem transferred : RawEntry witness split 119067 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119067 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119067 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=119067) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119067+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=119067) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119067 frame ∧
      Highway (fun i => orbit v (119067+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x580
