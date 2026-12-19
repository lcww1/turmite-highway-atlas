import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x298 212 0xe00000100200000000000000000000100200000000100200000100000000100000000100000100200000100200000000000000000000000100000000100000100200300000100000100000000100000000100200000100200000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 11261
#last_grid gridRef15x298 runRef15x298

namespace Ref15x298
def rule := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 166, 170, 172, 173, 175, 176, 177, 178, 179, 180, 181, 184, 187, 189, 190, 192, 193, 195, 198, 199, 202, 203, 204, 205, 206, 207, 210]
def split : Second.Split 13 := ⟨1,9,4,9,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000100200000000000000000000100200000000100200000100000000100000000100000100200000100200000000000000000000000100000000100000100200300000100000100000000100000000100200000100200000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 166, 170, 172, 173, 175, 176, 177, 178, 179, 180, 181, 184, 187, 189, 190, 192, 193, 195, 198, 199, 202, 203, 204, 205, 206, 207, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 166, 170, 172, 173, 175, 176, 177, 178, 179, 180, 181, 184, 187, 189, 190, 192, 193, 195, 198, 199, 202, 203, 204, 205, 206, 207, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 11261 (start 17) gridRef15x298 := runRef15x298

theorem grid : Lift.gate 212 14 17 frame split 87139
    (Carrier.stop 212 schedule gridRef15x298) = true := by decide +kernel

theorem entered : Lift.Entry rule 87139 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,41,49⟩ 211 17 87139
    (Carrier.stop 212 schedule gridRef15x298) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87139 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87139 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 166, 170, 172, 173, 175, 176, 177, 178, 179, 180, 181, 184, 187, 189, 190, 192, 193, 195, 198, 199, 202, 203, 204, 205, 206, 207, 210]

theorem transferred : RawEntry witness split 87139 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87139 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87139 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=87139) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87139+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=87139) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87139 frame ∧
      Highway (fun i => orbit v (87139+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x298
