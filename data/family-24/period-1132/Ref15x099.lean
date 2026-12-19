import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x099 215 0xe00000000100000100000100200000000100200000100000000000100000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 14874
#last_grid gridRef15x099 runRef15x099

namespace Ref15x099
def rule := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 208, 210, 212, 213]
def split : Second.Split 13 := ⟨0,7,1,10,4,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000000100000100000100200000000100200000100000000000100000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 208, 210, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 208, 210, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 14874 (start 18) gridRef15x099 := runRef15x099

theorem grid : Lift.gate 215 13 18 frame split 115817
    (Carrier.stop 215 schedule gridRef15x099) = true := by decide +kernel

theorem entered : Lift.Entry rule 115817 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-13,57,41⟩ 214 18 115817
    (Carrier.stop 215 schedule gridRef15x099) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115817 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115817 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 197, 198, 199, 201, 204, 205, 208, 210, 212, 213]

theorem transferred : RawEntry witness split 115817 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115817 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115817 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=115817) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115817+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=115817) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115817 frame ∧
      Highway (fun i => orbit v (115817+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x099
