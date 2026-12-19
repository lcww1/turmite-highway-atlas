import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x191 235 0x1001101200000100000100000000000100000000100000100000000100200300400000000000000100000100000000000100000000000000000100200000000100200300400500000100000000000100000000100200300400500600700000000100200300400500600700800900000100200000100200000100000000000100200000000100000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 9765
#last_grid gridRef17x191 runRef17x191

namespace Ref17x191
def rule := Lift.literal 234 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 107, 110, 114, 115, 116, 117, 118, 119, 120, 121, 122, 126, 127, 128, 129, 130, 133, 135, 141, 142, 143, 145, 147, 148, 151, 152, 153, 155, 158, 161, 171, 172, 180, 181, 183, 184, 185, 187, 193, 194, 197, 198, 199, 200, 201, 203, 204, 205, 207, 209, 210, 211, 212, 217, 218, 220, 222, 223, 225, 226, 227, 229, 231]
def split : Second.Split 15 := ⟨0,11,15,12,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-11),.south⟩
def schedule := 0x1001101200000100000100000000000100000000100000100000000100200300400000000000000100000100000000000100000000000000000100200000000100200300400500000100000000000100000000100200300400500600700000000100200300400500600700800900000100200000100200000100000000000100200000000100000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 107, 110, 114, 115, 116, 117, 118, 119, 120, 121, 122, 126, 127, 128, 129, 130, 133, 135, 141, 142, 143, 145, 147, 148, 151, 152, 153, 155, 158, 161, 171, 172, 180, 181, 183, 184, 185, 187, 193, 194, 197, 198, 199, 200, 201, 203, 204, 205, 207, 209, 210, 211, 212, 217, 218, 220, 222, 223, 225, 226, 227, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=234) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 107, 110, 114, 115, 116, 117, 118, 119, 120, 121, 122, 126, 127, 128, 129, 130, 133, 135, 141, 142, 143, 145, 147, 148, 151, 152, 153, 155, 158, 161, 171, 172, 180, 181, 183, 184, 185, 187, 193, 194, 197, 198, 199, 200, 201, 203, 204, 205, 207, 209, 210, 211, 212, 217, 218, 220, 222, 223, 225, 226, 227, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 9765 (start 22) gridRef17x191 := runRef17x191

theorem grid : Lift.gate 235 26 22 frame split 86275
    (Carrier.stop 235 schedule gridRef17x191) = true := by decide +kernel

theorem entered : Lift.Entry rule 86275 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-25,44,45⟩ 234 22 86275
    (Carrier.stop 235 schedule gridRef17x191) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86275 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86275 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 107, 110, 114, 115, 116, 117, 118, 119, 120, 121, 122, 126, 127, 128, 129, 130, 133, 135, 141, 142, 143, 145, 147, 148, 151, 152, 153, 155, 158, 161, 171, 172, 180, 181, 183, 184, 185, 187, 193, 194, 197, 198, 199, 200, 201, 203, 204, 205, 207, 209, 210, 211, 212, 217, 218, 220, 222, 223, 225, 226, 227, 229, 231]

theorem transferred : RawEntry witness split 86275 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86275 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86275 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=86275) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86275+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=86275) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86275 frame ∧
      Highway (fun i => orbit v (86275+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x191
