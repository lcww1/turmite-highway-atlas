import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-64,-2384,10,10⟩,0x71ffffbfcffbfeff3f8fe3f0,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 34298935532
def period : Nat := 212

def a0 : Packed := ⟨(-64,-2376),.south,0xa0a0b0000000001040706080e0a08000001040403080b08000000010101050608000000000000020606080a000000000002060806030000000000010404020000000000000101010000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-62,-2380),.north,0xb0c0c00000000010408080b100b090000020709090b0c090000000204080c0808000000000000050906080a000000000002070906030000000000010405030000000000000101010000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-58,-2384),.south,0xb0c0c00000000010408080b100b090000020709090b0c090000000204080d0908000000000000060b080a0b000000000103080e0b04000000000103080a050000000000020606030000000000000304020100000000000000010100000000⟩
def a192 : Packed := ⟨(-56,-2378),.north,0xb0c0c00000001030508080b100b090001050909090b0c090000020606080d0908000001040403080b080a0b000101010506080e0b04000000020606080a050000000002060806030000000000010404020100000000000101010100000000⟩
def a212 : Packed := ⟨(-62,-2378),.south,0xb0c0c00000001030609090c100b090102060a0a0b0d0d090001040706080e0a08000001040403080b080a0b000101010506080e0b04000000020606080a050000000002060806030000000000010404020100000000000101010100000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRRLLRRL.blank_if_entry
