import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder305 173 0xb00c00d00000000100200000100000000100200000100200300400500000000000000000100200000100200300400500600700000000000100000100200300400500000100000000100200300400500000000000000100000000000000000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 26 "" 16384 7169
#last_grid gridOrder305 runOrder305

namespace Order305
def rule := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 116, 117, 118, 119, 125, 126, 128, 134, 136, 137, 138, 146, 149, 150, 151, 152, 153, 159, 162, 163, 165, 168, 169]
def split : Second.Split 10 := ⟨3,0,8,4,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xb00c00d00000000100200000100000000100200000100200300400500000000000000000100200000100200300400500600700000000000100000100200300400500000100000000100200300400500000000000000100000000000000000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 116, 117, 118, 119, 125, 126, 128, 134, 136, 137, 138, 146, 149, 150, 151, 152, 153, 159, 162, 163, 165, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 116, 117, 118, 119, 125, 126, 128, 134, 136, 137, 138, 146, 149, 150, 151, 152, 153, 159, 162, 163, 165, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 7169 (start 26) gridOrder305 := runOrder305

theorem grid : Lift.gate 173 17 26 frame split 59896
    (Carrier.stop 173 schedule gridOrder305) = true := by decide +kernel

theorem entered : Lift.Entry rule 59896 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-21,51,38⟩ 172 26 59896
    (Carrier.stop 173 schedule gridOrder305) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59896 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59896 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 111, 112, 113, 114, 116, 117, 118, 119, 125, 126, 128, 134, 136, 137, 138, 146, 149, 150, 151, 152, 153, 159, 162, 163, 165, 168, 169]

theorem transferred : RawEntry witness split 59896 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59896 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59896 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=59896) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59896+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=59896) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59896 frame ∧
      Highway (fun i => orbit v (59896+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order305
