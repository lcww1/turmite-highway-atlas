import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x739 238 0xe00000100000100000100000100200000000100200000000000000100200300400000100200000000100200300400500000100000000100000000000100200300400000000000000100000000100200000100000100200000100200000100200000100200000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 15344
#last_grid gridRef15x739 runRef15x739

namespace Ref15x739
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 198, 199, 200, 202, 203, 205, 211, 212, 215, 220, 221, 222, 223, 226, 227, 230, 232, 234, 236]
def split : Second.Split 13 := ⟨4,4,11,6,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xe00000100000100000100000100200000000100200000000000000100200300400000100200000000100200300400500000100000000100000000000100200300400000000000000100000000100200000100000100200000100200000100200000100200000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 198, 199, 200, 202, 203, 205, 211, 212, 215, 220, 221, 222, 223, 226, 227, 230, 232, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 198, 199, 200, 202, 203, 205, 211, 212, 215, 220, 221, 222, 223, 226, 227, 230, 232, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 15344 (start 24) gridRef15x739 := runRef15x739

theorem grid : Lift.gate 238 20 24 frame split 119785
    (Carrier.stop 238 schedule gridRef15x739) = true := by decide +kernel

theorem entered : Lift.Entry rule 119785 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-20,55,56⟩ 237 24 119785
    (Carrier.stop 238 schedule gridRef15x739) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119785 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119785 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 190, 191, 192, 193, 198, 199, 200, 202, 203, 205, 211, 212, 215, 220, 221, 222, 223, 226, 227, 230, 232, 234, 236]

theorem transferred : RawEntry witness split 119785 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119785 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119785 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=119785) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119785+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=119785) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119785 frame ∧
      Highway (fun i => orbit v (119785+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x739
