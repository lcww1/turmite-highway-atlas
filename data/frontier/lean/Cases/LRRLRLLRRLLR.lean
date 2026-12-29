import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-520,962,9,8⟩,0x3ffffffffffffc3e07,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 2313795324
def period : Nat := 208

def a0 : Packed := ⟨(-512,964),.north,0x102020303010000000305040505020000060608090705020000000b01010805020000000000000604020000000000000000020000⟩
def a64 : Packed := ⟨(-516,968),.north,0x1010000000001010001030403040503010000050906070904000006080b0b0a09040000010c02020a09040000000000000706030000000000000000020000⟩
def a128 : Packed := ⟨(-518,968),.south,0x1010101000001010001030201010001030404070805020000050a0a0d0d07020006080d0f0e0b060200010c03030a09060200000000000706040100000000000000020000⟩
def a192 : Packed := ⟨(-514,966),.south,0x1020203030101010003050405050201040606080907050200060b0a0d0d08050206080d0f0e0b060402010c03030a09060402000000000706050402000000000000030201⟩
def a208 : Packed := ⟨(-514,966),.north,0x1020203030101010003050405050201040606080907050201070c0b0d0d080502080b0f100e0b060402020e04030a09060402000000000706050402000000000000030201⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRLLR.blank_if_entry
