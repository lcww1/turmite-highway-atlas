import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x661 238 0xd00000000100000100200000100000100000000000100200000000000100200000100000100000100200300400500600000100000000000100200000100000000100000000100200300000000100200300400000000100000000000000100000000000100000100200300400500600700000100000100000000000100000000000100000000100200300400000100200000100000100200300000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 8668
#last_grid gridRef14x661 runRef14x661

namespace Ref14x661
def rule := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 170, 172, 173, 174, 176, 177, 178, 179, 181, 182, 187, 188, 192, 193, 195, 196, 198, 201, 202, 203, 205, 212, 214, 216, 219, 220, 221, 224, 225, 226, 228, 230, 233, 235, 236]
def split : Second.Split 12 := ⟨5,4,1,4,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-11),.east⟩
def schedule := 0xd00000000100000100200000100000100000000000100200000000000100200000100000100000100200300400500600000100000000000100200000100000000100000000100200300000000100200300400000000100000000000000100000000000100000100200300400500600700000100000100000000000100000000000100000000100200300400000100200000100000100200300000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 170, 172, 173, 174, 176, 177, 178, 179, 181, 182, 187, 188, 192, 193, 195, 196, 198, 201, 202, 203, 205, 212, 214, 216, 219, 220, 221, 224, 225, 226, 228, 230, 233, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 170, 172, 173, 174, 176, 177, 178, 179, 181, 182, 187, 188, 192, 193, 195, 196, 198, 201, 202, 203, 205, 212, 214, 216, 219, 220, 221, 224, 225, 226, 228, 230, 233, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 8668 (start 17) gridRef14x661 := runRef14x661

theorem grid : Lift.gate 238 20 17 frame split 60434
    (Carrier.stop 238 schedule gridRef14x661) = true := by decide +kernel

theorem entered : Lift.Entry rule 60434 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,38,36⟩ 237 17 60434
    (Carrier.stop 238 schedule gridRef14x661) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60434 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60434 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 141, 144, 149, 150, 152, 153, 154, 156, 157, 158, 160, 162, 170, 172, 173, 174, 176, 177, 178, 179, 181, 182, 187, 188, 192, 193, 195, 196, 198, 201, 202, 203, 205, 212, 214, 216, 219, 220, 221, 224, 225, 226, 228, 230, 233, 235, 236]

theorem transferred : RawEntry witness split 60434 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60434 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60434 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=60434) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60434+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=60434) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60434 frame ∧
      Highway (fun i => orbit v (60434+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x661
