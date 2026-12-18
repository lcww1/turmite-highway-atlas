import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder144 166 0xa00b00000100200300400500000000100000000000000100200000100000100000000100200300000100000000100000000000000000100200000000000000000000000100200300400500600000100000100000100200000000000000100200300000100200300400500600000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 6796
#last_grid gridOrder144 runOrder144

namespace Order144
def rule := Lift.literal 165 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 114, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132, 133, 134, 136, 137, 139, 143, 144, 146, 148, 151, 152, 153, 154, 156, 157, 163]
def split : Second.Split 9 := ⟨5,1,5,1,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xa00b00000100200300400500000000100000000000000100200000100000100000000100200300000100000000100000000000000000100200000000000000000000000100200300400500600000100000100000100200000000000000100200300000100200300400500600000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 114, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132, 133, 134, 136, 137, 139, 143, 144, 146, 148, 151, 152, 153, 154, 156, 157, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=165) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 114, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132, 133, 134, 136, 137, 139, 143, 144, 146, 148, 151, 152, 153, 154, 156, 157, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 6796 (start 14) gridOrder144 := runOrder144

theorem grid : Lift.gate 166 13 14 frame split 45793
    (Carrier.stop 166 schedule gridOrder144) = true := by decide +kernel

theorem entered : Lift.Entry rule 45793 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-19,31,39⟩ 165 14 45793
    (Carrier.stop 166 schedule gridOrder144) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45793 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45793 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 114, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132, 133, 134, 136, 137, 139, 143, 144, 146, 148, 151, 152, 153, 154, 156, 157, 163]

theorem transferred : RawEntry witness split 45793 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45793 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45793 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45793) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45793+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45793) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45793 frame ∧
      Highway (fun i => orbit v (45793+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order144
