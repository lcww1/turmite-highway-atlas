import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x177 199 0xe00000000000000100000100000000000000000100000000100000100000000100000100200300000100200300400500000000000000000000100200000000100200000100200300400000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 15938
#last_grid gridRef15x177 runRef15x177

namespace Ref15x177
def rule := Lift.literal 198 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 157, 158, 161, 162, 163, 164, 165, 166, 172, 176, 178, 179, 181, 183, 184, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197]
def split : Second.Split 13 := ⟨1,0,9,9,11,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-23),.east⟩
def schedule := 0xe00000000000000100000100000000000000000100000000100000100000000100000100200300000100200300400500000000000000000000100200000000100200000100200300400000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 157, 158, 161, 162, 163, 164, 165, 166, 172, 176, 178, 179, 181, 183, 184, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 157, 158, 161, 162, 163, 164, 165, 166, 172, 176, 178, 179, 181, 183, 184, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 15938 (start 26) gridRef15x177 := runRef15x177

theorem grid : Lift.gate 199 15 26 frame split 124906
    (Carrier.stop 199 schedule gridRef15x177) = true := by decide +kernel

theorem entered : Lift.Entry rule 124906 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-26,51,53⟩ 198 26 124906
    (Carrier.stop 199 schedule gridRef15x177) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 124906 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 124906 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 157, 158, 161, 162, 163, 164, 165, 166, 172, 176, 178, 179, 181, 183, 184, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197]

theorem transferred : RawEntry witness split 124906 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 124906 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 124906 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=124906) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (124906+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=124906) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 124906 frame ∧
      Highway (fun i => orbit v (124906+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x177
