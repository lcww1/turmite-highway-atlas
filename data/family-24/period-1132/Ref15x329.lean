import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x329 237 0xe00000100000000000000100000100000100200000100200000000100200300000000000000100200000000100000100000100000000100200000100200300400000000000100000000000000100000100000000100200300400500600700800900000000000000000100200300000100200000100000000100200000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 28 "" 16384 14588
#last_grid gridRef15x329 runRef15x329

namespace Ref15x329
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 157, 158, 160, 163, 167, 168, 169, 170, 171, 181, 182, 184, 186, 187, 188, 189, 191, 192, 193, 198, 201, 202, 204, 206, 208, 209, 212, 213, 214, 215, 219, 220, 223, 226, 228, 230, 231, 232, 233, 235]
def split : Second.Split 13 := ⟨9,0,6,1,11,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000100000000000000100000100000100200000100200000000100200300000000000000100200000000100000100000100000000100200000100200300400000000000100000000000000100000100000000100200300400500600700800900000000000000000100200300000100200000100000000100200000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 157, 158, 160, 163, 167, 168, 169, 170, 171, 181, 182, 184, 186, 187, 188, 189, 191, 192, 193, 198, 201, 202, 204, 206, 208, 209, 212, 213, 214, 215, 219, 220, 223, 226, 228, 230, 231, 232, 233, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 157, 158, 160, 163, 167, 168, 169, 170, 171, 181, 182, 184, 186, 187, 188, 189, 191, 192, 193, 198, 201, 202, 204, 206, 208, 209, 212, 213, 214, 215, 219, 220, 223, 226, 228, 230, 231, 232, 233, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 14588 (start 28) gridRef15x329 := runRef15x329

theorem grid : Lift.gate 237 16 28 frame split 93957
    (Carrier.stop 237 schedule gridRef15x329) = true := by decide +kernel

theorem entered : Lift.Entry rule 93957 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-16,46,42⟩ 236 28 93957
    (Carrier.stop 237 schedule gridRef15x329) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93957 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93957 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 157, 158, 160, 163, 167, 168, 169, 170, 171, 181, 182, 184, 186, 187, 188, 189, 191, 192, 193, 198, 201, 202, 204, 206, 208, 209, 212, 213, 214, 215, 219, 220, 223, 226, 228, 230, 231, 232, 233, 235]

theorem transferred : RawEntry witness split 93957 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93957 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93957 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93957) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93957+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93957) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93957 frame ∧
      Highway (fun i => orbit v (93957+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x329
