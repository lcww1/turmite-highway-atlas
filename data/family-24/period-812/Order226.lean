import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder226 190 0xa00b00c00000000000100200000100000000100200300000000100200300400500600000100000000000000000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 29 "" 16384 7940
#last_grid gridOrder226 runOrder226

namespace Order226
def rule := Lift.literal 189 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 178, 179, 181, 184, 185, 186]
def split : Second.Split 9 := ⟨2,6,6,4,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00b00c00000000000100200000100000000100200300000000100200300400500600000100000000000000000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 178, 179, 181, 184, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=189) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 178, 179, 181, 184, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 7940 (start 29) gridOrder226 := runOrder226

theorem grid : Lift.gate 190 13 29 frame split 58443
    (Carrier.stop 190 schedule gridOrder226) = true := by decide +kernel

theorem entered : Lift.Entry rule 58443 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-15,40,40⟩ 189 29 58443
    (Carrier.stop 190 schedule gridOrder226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58443 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58443 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 161, 162, 163, 164, 166, 173, 174, 178, 179, 181, 184, 185, 186]

theorem transferred : RawEntry witness split 58443 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58443 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58443 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=58443) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58443+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=58443) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58443 frame ∧
      Highway (fun i => orbit v (58443+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order226
