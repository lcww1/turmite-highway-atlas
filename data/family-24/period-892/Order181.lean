import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder181 207 0xb00c00d00e00000000100200000100000000100200000000000000000000000000100200300400000100000000000000000000100000100000100200300000100200300000100200300400500600700800900000100200000100000000100200300400500600700000000000100200300000100200300000000000000000000000100200000100200000000100200000100000100200000000100000000000000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 16461
#last_grid gridOrder181 runOrder181

namespace Order181
def rule := Lift.literal 206 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 173, 174, 175, 176, 177, 178, 180, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 198, 201, 202]
def split : Second.Split 10 := ⟨1,7,5,6,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00c00d00e00000000100200000100000000100200000000000000000000000000100200300400000100000000000000000000100000100000100200300000100200300000100200300400500600700800900000100200000100000000100200300400500600700000000000100200300000100200300000000000000000000000100200000100200000000100200000100000100200000000100000000000000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 173, 174, 175, 176, 177, 178, 180, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 198, 201, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=206) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 173, 174, 175, 176, 177, 178, 180, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 198, 201, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 16461 (start 27) gridOrder181 := runOrder181

theorem grid : Lift.gate 207 17 27 frame split 86918
    (Carrier.stop 207 schedule gridOrder181) = true := by decide +kernel

theorem entered : Lift.Entry rule 86918 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-19,55,40⟩ 206 27 86918
    (Carrier.stop 207 schedule gridOrder181) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86918 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86918 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 173, 174, 175, 176, 177, 178, 180, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 198, 201, 202]

theorem transferred : RawEntry witness split 86918 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86918 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86918 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=86918) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86918+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=86918) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86918 frame ∧
      Highway (fun i => orbit v (86918+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order181
