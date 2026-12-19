import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x532 254 0x1000000000000000100000000000000100200000100000000100200000100000000100000000100000100200000100000000100000000000100000100200300000100200300000100200000100200300400000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 9188
#last_grid gridRef17x532 runRef17x532

namespace Ref17x532
def rule := Lift.literal 253 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 227, 229, 230, 232, 233, 235, 238, 239, 241, 244, 245, 246, 247, 249, 250, 251, 252]
def split : Second.Split 15 := ⟨10,8,11,2,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000000000000100000000000000100200000100000000100200000100000000100000000100000100200000100000000100000000000100000100200300000100200300000100200000100200300400000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 254 schedule :=
  Lift.checked (k:=253) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 227, 229, 230, 232, 233, 235, 238, 239, 241, 244, 245, 246, 247, 249, 250, 251, 252]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=253) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 227, 229, 230, 232, 233, 235, 238, 239, 241, 244, 245, 246, 247, 249, 250, 251, 252]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 254 schedule 9188 (start 27) gridRef17x532 := runRef17x532

theorem grid : Lift.gate 254 15 27 frame split 91558
    (Carrier.stop 254 schedule gridRef17x532) = true := by decide +kernel

theorem entered : Lift.Entry rule 91558 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-22,42,49⟩ 253 27 91558
    (Carrier.stop 254 schedule gridRef17x532) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91558 ≤ 253 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91558 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 252 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 227, 229, 230, 232, 233, 235, 238, 239, 241, 244, 245, 246, 247, 249, 250, 251, 252]

theorem transferred : RawEntry witness split 91558 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91558 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91558 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=91558) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91558+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=91558) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 253 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91558 frame ∧
      Highway (fun i => orbit v (91558+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=253) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x532
