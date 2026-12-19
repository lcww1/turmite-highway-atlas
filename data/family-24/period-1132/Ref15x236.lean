import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x236 223 0xe00000100200300400500000000000000000000000100200000000000100200300400500600000100000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 15605
#last_grid gridRef15x236 runRef15x236

namespace Ref15x236
def rule := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 204, 205, 206, 209, 210, 211, 212, 213, 214, 215, 221]
def split : Second.Split 13 := ⟨1,4,12,9,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200300400500000000000000000000000100200000000000100200300400500600000100000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 204, 205, 206, 209, 210, 211, 212, 213, 214, 215, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 204, 205, 206, 209, 210, 211, 212, 213, 214, 215, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 15605 (start 18) gridRef15x236 := runRef15x236

theorem grid : Lift.gate 223 13 18 frame split 118255
    (Carrier.stop 223 schedule gridRef15x236) = true := by decide +kernel

theorem entered : Lift.Entry rule 118255 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,54,42⟩ 222 18 118255
    (Carrier.stop 223 schedule gridRef15x236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118255 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118255 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 204, 205, 206, 209, 210, 211, 212, 213, 214, 215, 221]

theorem transferred : RawEntry witness split 118255 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118255 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118255 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=118255) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118255+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=118255) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118255 frame ∧
      Highway (fun i => orbit v (118255+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x236
