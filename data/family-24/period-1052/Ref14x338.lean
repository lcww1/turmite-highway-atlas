import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x338 165 0xd00000000100000000100000100000000000100000000100000100000000000000000100200300400500000100000000100000000000100200300000000000100000000100000100200000100200000000100200300000100200000000000100000100000100200000000000000000000000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 4966
#last_grid gridRef14x338 runRef14x338

namespace Ref14x338
def rule := Lift.literal 164 [12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 144, 145, 146, 148, 150, 151, 153, 154, 155, 157, 159, 160, 162, 163]
def split : Second.Split 12 := ⟨2,4,0,7,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-2),.west⟩
def schedule := 0xd00000000100000000100000100000000000100000000100000100000000000000000100200300400500000100000000100000000000100200300000000000100000000100000100200000100200000000100200300000100200000000000100000100000100200000000000000000000000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 144, 145, 146, 148, 150, 151, 153, 154, 155, 157, 159, 160, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=164) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 144, 145, 146, 148, 150, 151, 153, 154, 155, 157, 159, 160, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 4966 (start 19) gridRef14x338 := runRef14x338

theorem grid : Lift.gate 165 30 19 frame split 47840
    (Carrier.stop 165 schedule gridRef14x338) = true := by decide +kernel

theorem entered : Lift.Entry rule 47840 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,37,36⟩ 164 19 47840
    (Carrier.stop 165 schedule gridRef14x338) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47840 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47840 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [12, 26, 40, 54, 68, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 107, 111, 112, 115, 118, 120, 121, 123, 124, 125, 129, 130, 131, 133, 134, 136, 142, 143, 144, 145, 146, 148, 150, 151, 153, 154, 155, 157, 159, 160, 162, 163]

theorem transferred : RawEntry witness split 47840 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47840 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47840 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=47840) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47840+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=47840) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47840 frame ∧
      Highway (fun i => orbit v (47840+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x338
