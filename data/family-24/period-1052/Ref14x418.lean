import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x418 233 0xd00000000000000000100000100000000100200000100000100200000100200300000100000100000000100200300000000000000100000000000100000000100200300000000000100000100200300000100200300400000000000100200000100000000000100200000000000000100200000100000000100200300000100200000000100000000000100200000100200000100000000100200000000000000000000100200000100000000100200000000000100200000100200300000100000000100200000100000000000000000100200300000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 15881
#last_grid gridRef14x418 runRef14x418

namespace Ref14x418
def rule := Lift.literal 232 [12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 165, 166, 167, 169, 172, 173, 174, 179, 183, 185, 186, 187, 191, 192, 194, 195, 196, 198, 199, 200, 201, 205, 206, 208, 210, 214, 217, 219, 222, 223, 225, 227, 228, 229, 230, 231]
def split : Second.Split 12 := ⟨2,10,2,7,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-15),.south⟩
def schedule := 0xd00000000000000000100000100000000100200000100000100200000100200300000100000100000000100200300000000000000100000000000100000000100200300000000000100000100200300000100200300400000000000100200000100000000000100200000000000000100200000100000000100200300000100200000000100000000000100200000100200000100000000100200000000000000000000100200000100000000100200000000000100200000100200300000100000000100200000100000000000000000100200300000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 165, 166, 167, 169, 172, 173, 174, 179, 183, 185, 186, 187, 191, 192, 194, 195, 196, 198, 199, 200, 201, 205, 206, 208, 210, 214, 217, 219, 222, 223, 225, 227, 228, 229, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=232) (rs:=[12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 165, 166, 167, 169, 172, 173, 174, 179, 183, 185, 186, 187, 191, 192, 194, 195, 196, 198, 199, 200, 201, 205, 206, 208, 210, 214, 217, 219, 222, 223, 225, 227, 228, 229, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 15881 (start 26) gridRef14x418 := runRef14x418

theorem grid : Lift.gate 233 13 26 frame split 94795
    (Carrier.stop 233 schedule gridRef14x418) = true := by decide +kernel

theorem entered : Lift.Entry rule 94795 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-16,50,37⟩ 232 26 94795
    (Carrier.stop 233 schedule gridRef14x418) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94795 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94795 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 165, 166, 167, 169, 172, 173, 174, 179, 183, 185, 186, 187, 191, 192, 194, 195, 196, 198, 199, 200, 201, 205, 206, 208, 210, 214, 217, 219, 222, 223, 225, 227, 228, 229, 230, 231]

theorem transferred : RawEntry witness split 94795 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94795 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94795 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=94795) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94795+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=94795) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94795 frame ∧
      Highway (fun i => orbit v (94795+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x418
