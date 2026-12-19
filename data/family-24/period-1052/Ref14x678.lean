import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x678 224 0xd00000100200000100200000100200000000100000100200000100000000100000100000100200300000100200300400500000000100200000000000000000100000000100200000100200000000000000000000100200300000100200300000000100200000000100200300000000100000100000000100200000100200300000000000100000000000000100200300400000100000000000100000000000100000100000000000100000000000000100200300400000000000000000000100000000000100000100200000100000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 16609
#last_grid gridRef14x678 runRef14x678

namespace Ref14x678
def rule := Lift.literal 223 [12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 182, 183, 184, 185, 186, 189, 190, 196, 200, 202, 204, 205, 207, 210, 212, 213, 216, 219, 222]
def split : Second.Split 12 := ⟨5,2,10,4,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(32,-2),.east⟩
def schedule := 0xd00000100200000100200000100200000000100000100200000100000000100000100000100200300000100200300400500000000100200000000000000000100000000100200000100200000000000000000000100200300000100200300000000100200000000100200300000000100000100000000100200000100200300000000000100000000000000100200300400000100000000000100000000000100000100000000000100000000000000100200300400000000000000000000100000000000100000100200000100000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 182, 183, 184, 185, 186, 189, 190, 196, 200, 202, 204, 205, 207, 210, 212, 213, 216, 219, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=223) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 182, 183, 184, 185, 186, 189, 190, 196, 200, 202, 204, 205, 207, 210, 212, 213, 216, 219, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 16609 (start 20) gridRef14x678 := runRef14x678

theorem grid : Lift.gate 224 28 20 frame split 100712
    (Carrier.stop 224 schedule gridRef14x678) = true := by decide +kernel

theorem entered : Lift.Entry rule 100712 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,50,45⟩ 223 20 100712
    (Carrier.stop 224 schedule gridRef14x678) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100712 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100712 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 182, 183, 184, 185, 186, 189, 190, 196, 200, 202, 204, 205, 207, 210, 212, 213, 216, 219, 222]

theorem transferred : RawEntry witness split 100712 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100712 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100712 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=100712) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100712+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=100712) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100712 frame ∧
      Highway (fun i => orbit v (100712+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x678
