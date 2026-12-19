import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x725 245 0xe00000100200000100200000100000000000100000100000000100200300000000000000100000100200300000100200300000000000100200000100000100000000100000100000000100200000000100000000000100200000100000100000000000000100000100200300000000100200000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 17143
#last_grid gridRef15x725 runRef15x725

namespace Ref15x725
def rule := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 192, 193, 196, 197, 199, 201, 202, 204, 206, 209, 210, 211, 215, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 237, 240, 243]
def split : Second.Split 13 := ⟨6,8,2,4,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100200000100200000100000000000100000100000000100200300000000000000100000100200300000100200300000000000100200000100000100000000100000100000000100200000000100000000000100200000100000100000000000000100000100200300000000100200000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 192, 193, 196, 197, 199, 201, 202, 204, 206, 209, 210, 211, 215, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 237, 240, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 192, 193, 196, 197, 199, 201, 202, 204, 206, 209, 210, 211, 215, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 237, 240, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 17143 (start 17) gridRef15x725 := runRef15x725

theorem grid : Lift.gate 245 28 17 frame split 112343
    (Carrier.stop 245 schedule gridRef15x725) = true := by decide +kernel

theorem entered : Lift.Entry rule 112343 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-27,39,54⟩ 244 17 112343
    (Carrier.stop 245 schedule gridRef15x725) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112343 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112343 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 192, 193, 196, 197, 199, 201, 202, 204, 206, 209, 210, 211, 215, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 237, 240, 243]

theorem transferred : RawEntry witness split 112343 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112343 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112343 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=112343) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112343+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=112343) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112343 frame ∧
      Highway (fun i => orbit v (112343+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x725
