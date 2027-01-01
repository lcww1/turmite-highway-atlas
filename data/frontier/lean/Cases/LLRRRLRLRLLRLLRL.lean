import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRLRLLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨3957,189,13,6⟩,0x1c7dffefffffffffdffc,⟨[.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 54095690612
def period : Nat := 204

def a0 : Packed := ⟨(3962,194),.south,0x104000000080c0b0b08000000020606030407070707060000000203030305050505030201000000000002020202020200000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(3958,190),.south,0x1040000000b100c0c0900000002060605080d0d0909080000000203030509090908050402000000000002020204040302010000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(3966,194),.north,0x102040000000b100c0c0900000104070605080d0d090908000001040403060a0a0a08050402000101010306060606050402010000000104040404020101010000000001010101010100000000⟩
def a192 : Packed := ⟨(3968,190),.south,0x103050000000b100c0c09000102060a0806080d0d090908000104070705070b0b0b08050402020605020306070707060402010202020305050505030201010000000002020202020200000000⟩
def a204 : Packed := ⟨(3964,192),.south,0x103050000000b100c0c09000102060a0807090d0d090908000104070806080c0b0b08050402020606030407070707060402010203030305050505030201010000000002020202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRLRLLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLRLLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLRLLRLLRL.blank_if_entry
