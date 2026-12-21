import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-838,-519,9,11⟩,0xfcfe7f1fbfdfeffffffffe7f,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(-2,0)⟩
def clock : Nat := 3417998484
def period : Nat := 212

def a0 : Packed := ⟨(-830,-518),.north,0x4020000000000000007040201010000000000080504010000000f0f0a0805020000000f0a080604020000000e080603020000000c0b07040200000000070604020000000000040302000000000000000000000000000000⟩
def a64 : Packed := ⟨(-834,-512),.north,0x40200000000000000070402010100000000000906040100000011110c0b0602000000110f0b0806020000000f0b0a06040100000d0c08070502010000080705040201000000050402010100000000000000000000000000⟩
def a128 : Packed := ⟨(-832,-516),.south,0x101000000000000050402010000000000080705020100000000000b09050201000011110c0b070401000011100d0907040100000f0e0d08060201000d0c0a090603010000080807050201000000050504020100000000000001010000000000⟩
def a192 : Packed := ⟨(-836,-514),.south,0x202000000000000050504020000000000080807040201010000000d0d080504010011110f0f090704010011110f0a070402010010100e08060201000d0d0c0b0703010000080807060301000000050504020100000000000001010000000000⟩
def a212 : Packed := ⟨(-832,-518),.north,0x202000000000000050504020000000000080807040201010000000d0d080504010011110f0f0a0805020011110f0a080604020010100e08060302000d0d0c0b0704020000080807060402000000050504030200000000000002020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLLRLRLL.blank_if_entry
