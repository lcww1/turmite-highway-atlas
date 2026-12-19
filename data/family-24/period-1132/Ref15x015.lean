import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x015 221 0xe00000000000100200300000000100000000000000000100200000100000100200000100200300400500600000100200000000100000100000000100000100000100000000000000100200000100000000000000000000100200000000000000100200000000000000100000000000000100200300000100000100200300000100000000100000000000100200000100200000000100000000000100200000000000100200300400000100000000000000000000000000000100200000000100000100000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 10435
#last_grid gridRef15x015 runRef15x015

namespace Ref15x015
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 90, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 113, 114, 115, 118, 119, 120, 122, 123, 126, 129, 130, 131, 133, 134, 136, 140, 142, 146, 147, 148, 149, 151, 152, 153, 154, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 176, 178, 180, 182, 183, 185, 187, 188, 191, 198, 201, 203, 206, 207, 208, 209, 210, 212, 213, 217, 218, 219]
def split : Second.Split 13 := ⟨10,10,12,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,6),.north⟩
def schedule := 0xe00000000000100200300000000100000000000000000100200000100000100200000100200300400500600000100200000000100000100000000100000100000100000000000000100200000100000000000000000000100200000000000000100200000000000000100000000000000100200300000100000100200300000100000000100000000000100200000100200000000100000000000100200000000000100200300400000100000000000000000000000000000100200000000100000100000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 113, 114, 115, 118, 119, 120, 122, 123, 126, 129, 130, 131, 133, 134, 136, 140, 142, 146, 147, 148, 149, 151, 152, 153, 154, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 176, 178, 180, 182, 183, 185, 187, 188, 191, 198, 201, 203, 206, 207, 208, 209, 210, 212, 213, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 113, 114, 115, 118, 119, 120, 122, 123, 126, 129, 130, 131, 133, 134, 136, 140, 142, 146, 147, 148, 149, 151, 152, 153, 154, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 176, 178, 180, 182, 183, 185, 187, 188, 191, 198, 201, 203, 206, 207, 208, 209, 210, 212, 213, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 10435 (start 22) gridRef15x015 := runRef15x015

theorem grid : Lift.gate 221 31 22 frame split 82285
    (Carrier.stop 221 schedule gridRef15x015) = true := by decide +kernel

theorem entered : Lift.Entry rule 82285 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,40,48⟩ 220 22 82285
    (Carrier.stop 221 schedule gridRef15x015) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82285 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82285 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 90, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 113, 114, 115, 118, 119, 120, 122, 123, 126, 129, 130, 131, 133, 134, 136, 140, 142, 146, 147, 148, 149, 151, 152, 153, 154, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 176, 178, 180, 182, 183, 185, 187, 188, 191, 198, 201, 203, 206, 207, 208, 209, 210, 212, 213, 217, 218, 219]

theorem transferred : RawEntry witness split 82285 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82285 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82285 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=82285) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82285+i)) 1132 (2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=82285) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82285 frame ∧
      Highway (fun i => orbit v (82285+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x015
