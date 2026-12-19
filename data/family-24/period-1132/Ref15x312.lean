import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x312 237 0xe00000000100000000100000000100200300400500000000100200300000000100200000100200000000100200000100200000100000100000100000000000000100000100200000000100200000000000000100000000100000100200300000000000100000000100000000000100000100000000000000100000100000100200300000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 19524
#last_grid gridRef15x312 runRef15x312

namespace Ref15x312
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 182, 183, 184, 185, 188, 189, 192, 194, 195, 196, 197, 199, 201, 203, 206, 209, 210, 213, 216, 217, 221, 222, 228, 229, 231, 232, 234, 235]
def split : Second.Split 13 := ⟨9,1,9,1,10,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-23),.east⟩
def schedule := 0xe00000000100000000100000000100200300400500000000100200300000000100200000100200000000100200000100200000100000100000100000000000000100000100200000000100200000000000000100000000100000100200300000000000100000000100000000000100000100000000000000100000100000100200300000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 182, 183, 184, 185, 188, 189, 192, 194, 195, 196, 197, 199, 201, 203, 206, 209, 210, 213, 216, 217, 221, 222, 228, 229, 231, 232, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 182, 183, 184, 185, 188, 189, 192, 194, 195, 196, 197, 199, 201, 203, 206, 209, 210, 213, 216, 217, 221, 222, 228, 229, 231, 232, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 19524 (start 22) gridRef15x312 := runRef15x312

theorem grid : Lift.gate 237 15 22 frame split 116730
    (Carrier.stop 237 schedule gridRef15x312) = true := by decide +kernel

theorem entered : Lift.Entry rule 116730 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-26,47,45⟩ 236 22 116730
    (Carrier.stop 237 schedule gridRef15x312) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 116730 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 116730 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 182, 183, 184, 185, 188, 189, 192, 194, 195, 196, 197, 199, 201, 203, 206, 209, 210, 213, 216, 217, 221, 222, 228, 229, 231, 232, 234, 235]

theorem transferred : RawEntry witness split 116730 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 116730 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 116730 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=116730) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (116730+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=116730) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 116730 frame ∧
      Highway (fun i => orbit v (116730+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x312
