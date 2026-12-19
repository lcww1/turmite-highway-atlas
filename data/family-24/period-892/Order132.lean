import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder132 205 0xb00c00000000000000000000100200300000100000000100200000000000000000100000100000000100200300400000000000000000000100000100000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000100200300400500600000000100200300000100200300000000000000100200300400500000100200300000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 7118
#last_grid gridOrder132 runOrder132

namespace Order132
def rule := Lift.literal 204 [10, 22, 34, 46, 58, 69, 73, 79, 80, 81, 82, 86, 90, 91, 98, 99, 110, 122, 134, 146, 158, 164, 166, 168, 169, 170, 171, 172, 173, 178, 179, 181, 183, 184, 185, 186, 187, 190, 191, 193, 197, 198, 199, 200, 201, 202]
def split : Second.Split 10 := ⟨1,3,0,6,5,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-19),.east⟩
def schedule := 0xb00c00000000000000000000100200300000100000000100200000000000000000100000100000000100200300400000000000000000000100000100000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000100200300400500600000000100200300000100200300000000000000100200300400500000100200300000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[10, 22, 34, 46, 58, 69, 73, 79, 80, 81, 82, 86, 90, 91, 98, 99, 110, 122, 134, 146, 158, 164, 166, 168, 169, 170, 171, 172, 173, 178, 179, 181, 183, 184, 185, 186, 187, 190, 191, 193, 197, 198, 199, 200, 201, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=204) (rs:=[10, 22, 34, 46, 58, 69, 73, 79, 80, 81, 82, 86, 90, 91, 98, 99, 110, 122, 134, 146, 158, 164, 166, 168, 169, 170, 171, 172, 173, 178, 179, 181, 183, 184, 185, 186, 187, 190, 191, 193, 197, 198, 199, 200, 201, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 7118 (start 23) gridOrder132 := runOrder132

theorem grid : Lift.gate 205 16 23 frame split 67538
    (Carrier.stop 205 schedule gridOrder132) = true := by decide +kernel

theorem entered : Lift.Entry rule 67538 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,40,48⟩ 204 23 67538
    (Carrier.stop 205 schedule gridOrder132) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67538 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67538 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [10, 22, 34, 46, 58, 69, 73, 79, 80, 81, 82, 86, 90, 91, 98, 99, 110, 122, 134, 146, 158, 164, 166, 168, 169, 170, 171, 172, 173, 178, 179, 181, 183, 184, 185, 186, 187, 190, 191, 193, 197, 198, 199, 200, 201, 202]

theorem transferred : RawEntry witness split 67538 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67538 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67538 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67538) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67538+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67538) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67538 frame ∧
      Highway (fun i => orbit v (67538+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order132
