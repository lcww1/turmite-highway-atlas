import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x391 189 0xe00000100200000000000000100200300400000100200000100000000100000000100200300000100200000100200300400000100000000000100200300000100200000000000000100000000000000000000000100200300000000100000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 4217
#last_grid gridRef15x391 runRef15x391

namespace Ref15x391
def rule := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 152, 153, 155, 160, 163, 167, 168, 170, 171, 173, 176, 181, 182, 183, 184, 187]
def split : Second.Split 13 := ⟨2,3,13,8,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200000000000000100200300400000100200000100000000100000000100200300000100200000100200300400000100000000000100200300000100200000000000000100000000000000000000000100200300000000100000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 152, 153, 155, 160, 163, 167, 168, 170, 171, 173, 176, 181, 182, 183, 184, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 152, 153, 155, 160, 163, 167, 168, 170, 171, 173, 176, 181, 182, 183, 184, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 4217 (start 12) gridRef15x391 := runRef15x391

theorem grid : Lift.gate 189 13 12 frame split 46991
    (Carrier.stop 189 schedule gridRef15x391) = true := by decide +kernel

theorem entered : Lift.Entry rule 46991 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,35,36⟩ 188 12 46991
    (Carrier.stop 189 schedule gridRef15x391) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46991 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46991 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 147, 151, 152, 153, 155, 160, 163, 167, 168, 170, 171, 173, 176, 181, 182, 183, 184, 187]

theorem transferred : RawEntry witness split 46991 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46991 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46991 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46991) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46991+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46991) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46991 frame ∧
      Highway (fun i => orbit v (46991+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x391
