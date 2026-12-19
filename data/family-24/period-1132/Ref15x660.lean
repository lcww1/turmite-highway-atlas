import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x660 226 0xe00000100000100200000100000100000000100200300000000000100200000100000100000000000100200300400500600000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 12507
#last_grid gridRef15x660 runRef15x660

namespace Ref15x660
def rule := Lift.literal 225 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 214, 215, 217, 219, 222, 224]
def split : Second.Split 13 := ⟨3,11,2,7,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,21),.west⟩
def schedule := 0xe00000100000100200000100000100000000100200300000000000100200000100000100000000000100200300400500600000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 214, 215, 217, 219, 222, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=225) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 214, 215, 217, 219, 222, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 12507 (start 23) gridRef15x660 := runRef15x660

theorem grid : Lift.gate 226 21 23 frame split 93714
    (Carrier.stop 226 schedule gridRef15x660) = true := by decide +kernel

theorem entered : Lift.Entry rule 93714 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-11,45,42⟩ 225 23 93714
    (Carrier.stop 226 schedule gridRef15x660) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93714 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93714 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 214, 215, 217, 219, 222, 224]

theorem transferred : RawEntry witness split 93714 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93714 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93714 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93714) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93714+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93714) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93714 frame ∧
      Highway (fun i => orbit v (93714+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x660
