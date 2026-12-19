import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder179 216 0xb00c00d00e00f00000000000100200300400500600700800900a00000000000100200000000100200000000100000100200000000000000100200300000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 32 "" 16384 9481
#last_grid gridOrder179 runOrder179

namespace Order179
def rule := Lift.literal 215 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 179, 180, 181, 182, 185, 187, 188, 191, 192, 195, 196, 197, 208, 209, 210]
def split : Second.Split 10 := ⟨1,7,3,6,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-15),.south⟩
def schedule := 0xb00c00d00e00f00000000000100200300400500600700800900a00000000000100200000000100200000000100000100200000000000000100200300000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 179, 180, 181, 182, 185, 187, 188, 191, 192, 195, 196, 197, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=215) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 179, 180, 181, 182, 185, 187, 188, 191, 192, 195, 196, 197, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 9481 (start 32) gridOrder179 := runOrder179

theorem grid : Lift.gate 216 13 32 frame split 87311
    (Carrier.stop 216 schedule gridOrder179) = true := by decide +kernel

theorem entered : Lift.Entry rule 87311 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-16,49,47⟩ 215 32 87311
    (Carrier.stop 216 schedule gridOrder179) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87311 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87311 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 179, 180, 181, 182, 185, 187, 188, 191, 192, 195, 196, 197, 208, 209, 210]

theorem transferred : RawEntry witness split 87311 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87311 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87311 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=87311) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87311+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=87311) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87311 frame ∧
      Highway (fun i => orbit v (87311+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order179
