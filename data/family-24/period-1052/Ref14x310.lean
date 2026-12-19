import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x310 170 0xd00e00f01001101200000100200000000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 3502
#last_grid gridRef14x310 runRef14x310

namespace Ref14x310
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 160, 163]
def split : Second.Split 12 := ⟨7,9,1,2,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00f01001101200000100200000000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 160, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 160, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3502 (start 19) gridRef14x310 := runRef14x310

theorem grid : Lift.gate 170 22 19 frame split 38866
    (Carrier.stop 170 schedule gridRef14x310) = true := by decide +kernel

theorem entered : Lift.Entry rule 38866 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,36,36⟩ 169 19 38866
    (Carrier.stop 170 schedule gridRef14x310) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38866 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38866 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 160, 163]

theorem transferred : RawEntry witness split 38866 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38866 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38866 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38866) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38866+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38866) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38866 frame ∧
      Highway (fun i => orbit v (38866+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x310
