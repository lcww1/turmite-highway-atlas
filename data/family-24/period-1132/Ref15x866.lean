import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x866 188 0xe00f00000000000100000100000000100200000000000000100000100000100200300000100000000000100200000000100200000100200000000000100200000000100200300000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2700
#last_grid gridRef15x866 runRef15x866

namespace Ref15x866
def rule := Lift.literal 187 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 145, 148, 149, 150, 153, 156, 157, 160, 161, 162, 164, 168, 170, 172, 173, 174, 175, 178, 179, 181, 183, 184, 185]
def split : Second.Split 13 := ⟨5,10,1,5,1,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f00000000000100000100000000100200000000000000100000100000100200300000100000000000100200000000100200000100200000000000100200000000100200300000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 145, 148, 149, 150, 153, 156, 157, 160, 161, 162, 164, 168, 170, 172, 173, 174, 175, 178, 179, 181, 183, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=187) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 145, 148, 149, 150, 153, 156, 157, 160, 161, 162, 164, 168, 170, 172, 173, 174, 175, 178, 179, 181, 183, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 2700 (start 11) gridRef15x866 := runRef15x866

theorem grid : Lift.gate 188 20 11 frame split 32030
    (Carrier.stop 188 schedule gridRef15x866) = true := by decide +kernel

theorem entered : Lift.Entry rule 32030 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,34,35⟩ 187 11 32030
    (Carrier.stop 188 schedule gridRef15x866) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32030 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32030 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 145, 148, 149, 150, 153, 156, 157, 160, 161, 162, 164, 168, 170, 172, 173, 174, 175, 178, 179, 181, 183, 184, 185]

theorem transferred : RawEntry witness split 32030 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32030 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32030 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32030) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32030+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32030) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32030 frame ∧
      Highway (fun i => orbit v (32030+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x866
