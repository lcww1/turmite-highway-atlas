import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x128 190 0xd00000000000100000100200000000000100000100000100000000100000000000100200300000100200000000100000100000100000100200000100200300000100000100200300400500600000000000000000100000100200000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 7896
#last_grid gridRef14x128 runRef14x128

namespace Ref14x128
def rule := Lift.literal 189 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 138, 145, 147, 151, 154, 156, 158, 160, 161, 164, 168, 169, 170, 172, 173, 175, 177, 179, 180, 181, 184, 186, 187, 188]
def split : Second.Split 12 := ⟨9,1,1,0,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-21),.east⟩
def schedule := 0xd00000000000100000100200000000000100000100000100000000100000000000100200300000100200000000100000100000100000100200000100200300000100000100200300400500600000000000000000100000100200000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 138, 145, 147, 151, 154, 156, 158, 160, 161, 164, 168, 169, 170, 172, 173, 175, 177, 179, 180, 181, 184, 186, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 138, 145, 147, 151, 154, 156, 158, 160, 161, 164, 168, 169, 170, 172, 173, 175, 177, 179, 180, 181, 184, 186, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 7896 (start 24) gridRef14x128 := runRef14x128

theorem grid : Lift.gate 190 15 24 frame split 70714
    (Carrier.stop 190 schedule gridRef14x128) = true := by decide +kernel

theorem entered : Lift.Entry rule 70714 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,49,43⟩ 189 24 70714
    (Carrier.stop 190 schedule gridRef14x128) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70714 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70714 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 138, 145, 147, 151, 154, 156, 158, 160, 161, 164, 168, 169, 170, 172, 173, 175, 177, 179, 180, 181, 184, 186, 187, 188]

theorem transferred : RawEntry witness split 70714 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70714 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70714 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=70714) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70714+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=70714) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70714 frame ∧
      Highway (fun i => orbit v (70714+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x128
