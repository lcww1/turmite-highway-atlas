import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x608 208 0xd00e00000100200000100200000000100000000100000000000100200300400000000000000000000100000000100200000100000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 29 "" 16384 10170
#last_grid gridRef14x608 runRef14x608

namespace Ref14x608
def rule := Lift.literal 207 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 175, 178, 179, 181, 182, 183, 184, 185, 186, 191, 192, 193, 195, 196, 198, 199, 202, 205]
def split : Second.Split 12 := ⟨4,2,10,5,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-8),.south⟩
def schedule := 0xd00e00000100200000100200000000100000000100000000000100200300400000000000000000000100000000100200000100000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 175, 178, 179, 181, 182, 183, 184, 185, 186, 191, 192, 193, 195, 196, 198, 199, 202, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=207) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 175, 178, 179, 181, 182, 183, 184, 185, 186, 191, 192, 193, 195, 196, 198, 199, 202, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 10170 (start 29) gridRef14x608 := runRef14x608

theorem grid : Lift.gate 208 13 29 frame split 68977
    (Carrier.stop 208 schedule gridRef14x608) = true := by decide +kernel

theorem entered : Lift.Entry rule 68977 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-9,45,32⟩ 207 29 68977
    (Carrier.stop 208 schedule gridRef14x608) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68977 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68977 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 175, 178, 179, 181, 182, 183, 184, 185, 186, 191, 192, 193, 195, 196, 198, 199, 202, 205]

theorem transferred : RawEntry witness split 68977 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68977 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68977 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=68977) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68977+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=68977) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68977 frame ∧
      Highway (fun i => orbit v (68977+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x608
