import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x267 240 0xe00000000000000100200000000000000100000000100000100000100000000000000100000000100000100200300000000100000000100200000100000000000100000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 19260
#last_grid gridRef15x267 runRef15x267

namespace Ref15x267
def rule := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 207, 208, 212, 214, 215, 217, 218, 219, 220, 222, 224, 226, 227, 229, 230, 231, 232, 235, 236, 237, 238]
def split : Second.Split 13 := ⟨1,7,1,9,4,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000000000000100200000000000000100000000100000100000100000000000000100000000100000100200300000000100000000100200000100000000000100000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 207, 208, 212, 214, 215, 217, 218, 219, 220, 222, 224, 226, 227, 229, 230, 231, 232, 235, 236, 237, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 207, 208, 212, 214, 215, 217, 218, 219, 220, 222, 224, 226, 227, 229, 230, 231, 232, 235, 236, 237, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 19260 (start 18) gridRef15x267 := runRef15x267

theorem grid : Lift.gate 240 13 18 frame split 129925
    (Carrier.stop 240 schedule gridRef15x267) = true := by decide +kernel

theorem entered : Lift.Entry rule 129925 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-13,55,41⟩ 239 18 129925
    (Carrier.stop 240 schedule gridRef15x267) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 129925 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 129925 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 207, 208, 212, 214, 215, 217, 218, 219, 220, 222, 224, 226, 227, 229, 230, 231, 232, 235, 236, 237, 238]

theorem transferred : RawEntry witness split 129925 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 129925 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 129925 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=129925) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (129925+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=129925) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 129925 frame ∧
      Highway (fun i => orbit v (129925+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x267
