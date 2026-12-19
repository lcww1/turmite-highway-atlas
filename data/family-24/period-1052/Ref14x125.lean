import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x125 228 0xd00000000100000000000000000100000000100000100200000000100200300400000100200300400500600000000000100200000000000100200300400500600700000100000100200000000100200300400000100000000000000000000000100200000000100200300400500600700000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 17212
#last_grid gridRef14x125 runRef14x125

namespace Ref14x125
def rule := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 183, 191, 192, 193, 196, 197, 198, 205, 210, 211, 214, 216, 217, 219, 220, 221, 222, 223, 225, 226]
def split : Second.Split 12 := ⟨9,1,4,0,9,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-24),.south⟩
def schedule := 0xd00000000100000000000000000100000000100000100200000000100200300400000100200300400500600000000000100200000000000100200300400500600700000100000100200000000100200300400000100000000000000000000000100200000000100200300400500600700000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 183, 191, 192, 193, 196, 197, 198, 205, 210, 211, 214, 216, 217, 219, 220, 221, 222, 223, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 183, 191, 192, 193, 196, 197, 198, 205, 210, 211, 214, 216, 217, 219, 220, 221, 222, 223, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 17212 (start 23) gridRef14x125 := runRef14x125

theorem grid : Lift.gate 228 18 23 frame split 123017
    (Carrier.stop 228 schedule gridRef14x125) = true := by decide +kernel

theorem entered : Lift.Entry rule 123017 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-30,49,52⟩ 227 23 123017
    (Carrier.stop 228 schedule gridRef14x125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 123017 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 123017 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 183, 191, 192, 193, 196, 197, 198, 205, 210, 211, 214, 216, 217, 219, 220, 221, 222, 223, 225, 226]

theorem transferred : RawEntry witness split 123017 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 123017 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 123017 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=123017) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (123017+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=123017) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 123017 frame ∧
      Highway (fun i => orbit v (123017+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x125
