import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x793 243 0x1000000100000100000000100000000100000100000100200000000100000100000100000000100000100200300400000000100200300400500600000100200000000100000100000100000100000000100000100000000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 22543
#last_grid gridRef17x793 runRef17x793

namespace Ref17x793
def rule := Lift.literal 242 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 188, 190, 191, 193, 195, 197, 199, 200, 203, 210, 211, 216, 218, 219, 221, 223, 225, 226, 229, 231, 233, 234, 236, 237, 239, 241]
def split : Second.Split 15 := ⟨9,6,6,3,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000100000100000000100000000100000100000100200000000100000100000100000000100000100200300400000000100200300400500600000100200000000100000100000100000100000000100000100000000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 188, 190, 191, 193, 195, 197, 199, 200, 203, 210, 211, 216, 218, 219, 221, 223, 225, 226, 229, 231, 233, 234, 236, 237, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=242) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 188, 190, 191, 193, 195, 197, 199, 200, 203, 210, 211, 216, 218, 219, 221, 223, 225, 226, 229, 231, 233, 234, 236, 237, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 22543 (start 24) gridRef17x793 := runRef17x793

theorem grid : Lift.gate 243 17 24 frame split 146051
    (Carrier.stop 243 schedule gridRef17x793) = true := by decide +kernel

theorem entered : Lift.Entry rule 146051 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,49,53⟩ 242 24 146051
    (Carrier.stop 243 schedule gridRef17x793) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 146051 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 146051 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 188, 190, 191, 193, 195, 197, 199, 200, 203, 210, 211, 216, 218, 219, 221, 223, 225, 226, 229, 231, 233, 234, 236, 237, 239, 241]

theorem transferred : RawEntry witness split 146051 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 146051 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 146051 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=146051) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (146051+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=146051) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 146051 frame ∧
      Highway (fun i => orbit v (146051+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x793
