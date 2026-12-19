import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder140 198 0xb00c00d00e00f01001101201300000000100000000000100200300000000000000000000000000100000100000000000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 7479
#last_grid gridOrder140 runOrder140

namespace Order140
def rule := Lift.literal 197 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 165, 166, 167, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 187, 188]
def split : Second.Split 10 := ⟨1,3,8,6,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,10),.north⟩
def schedule := 0xb00c00d00e00f01001101201300000000100000000000100200300000000000000000000000000100000100000000000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 165, 166, 167, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=197) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 165, 166, 167, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 7479 (start 20) gridOrder140 := runOrder140

theorem grid : Lift.gate 198 15 20 frame split 55693
    (Carrier.stop 198 schedule gridOrder140) = true := by decide +kernel

theorem entered : Lift.Entry rule 55693 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-25,38,39⟩ 197 20 55693
    (Carrier.stop 198 schedule gridOrder140) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55693 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55693 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 165, 166, 167, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 187, 188]

theorem transferred : RawEntry witness split 55693 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55693 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55693 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=55693) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55693+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=55693) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55693 frame ∧
      Highway (fun i => orbit v (55693+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order140
