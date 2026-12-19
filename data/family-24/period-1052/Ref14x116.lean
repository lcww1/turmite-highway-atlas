import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x116 216 0xd00e00000100200300000100000000100200300000100200000000000000100200300000000000100000000100200000100000000100000000100000000100000000100000100000000000100000000100200000100000000100000000000100200300000000100200000000100000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 6862
#last_grid gridRef14x116 runRef14x116

namespace Ref14x116
def rule := Lift.literal 215 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 138, 142, 144, 145, 148, 149, 153, 154, 155, 157, 158, 160, 163, 164, 166, 167, 168, 170, 172, 173, 175, 176, 178, 179, 181, 182, 184, 187, 188, 190, 191, 192, 196, 197, 198, 199, 202, 206, 207, 209, 213]
def split : Second.Split 12 := ⟨9,2,0,0,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00000100200300000100000000100200300000100200000000000000100200300000000000100000000100200000100000000100000000100000000100000000100000100000000000100000000100200000100000000100000000000100200300000000100200000000100000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 138, 142, 144, 145, 148, 149, 153, 154, 155, 157, 158, 160, 163, 164, 166, 167, 168, 170, 172, 173, 175, 176, 178, 179, 181, 182, 184, 187, 188, 190, 191, 192, 196, 197, 198, 199, 202, 206, 207, 209, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=215) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 138, 142, 144, 145, 148, 149, 153, 154, 155, 157, 158, 160, 163, 164, 166, 167, 168, 170, 172, 173, 175, 176, 178, 179, 181, 182, 184, 187, 188, 190, 191, 192, 196, 197, 198, 199, 202, 206, 207, 209, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6862 (start 19) gridRef14x116 := runRef14x116

theorem grid : Lift.gate 216 13 19 frame split 61129
    (Carrier.stop 216 schedule gridRef14x116) = true := by decide +kernel

theorem entered : Lift.Entry rule 61129 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,39,42⟩ 215 19 61129
    (Carrier.stop 216 schedule gridRef14x116) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61129 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61129 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 138, 142, 144, 145, 148, 149, 153, 154, 155, 157, 158, 160, 163, 164, 166, 167, 168, 170, 172, 173, 175, 176, 178, 179, 181, 182, 184, 187, 188, 190, 191, 192, 196, 197, 198, 199, 202, 206, 207, 209, 213]

theorem transferred : RawEntry witness split 61129 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61129 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61129 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=61129) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61129+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=61129) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61129 frame ∧
      Highway (fun i => orbit v (61129+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x116
