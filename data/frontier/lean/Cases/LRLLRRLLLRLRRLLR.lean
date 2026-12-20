import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-782,-252,11,9⟩,0x3e7fc7bdffbff3fffffff9ff,⟨[.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.right,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 822711330
def period : Nat := 236

def a0 : Packed := ⟨(-773,-245),.south,0x50300000000000c0d0e0a07050201000000000c0a0b0b00030100000006090a0c0c0703010000000607090b0806050200000000030305040405020000000101010202020201000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-779,-245),.south,0x60502020100000d0e0f0d0a070403010000000e0d0f0e000402000000080c0c0d0e0904020000000809090b0a09060200000000030305050505020000000101010202020201000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-773,-251),.south,0x60502020100000d0e0f0d0a070504010000000e0d0f0e000503000000080c0c0d0e0a07050201000809090b0a0a0a0703010000030306060608060301010302020303030304030101010101000000000101000000000000000000000000⟩
def a192 : Packed := ⟨(-779,-249),.south,0x60502020100000d0e0f0d0a070504010000000e0d0f0e000503000000080c0c0d0e0a07050201000809090b0a0b0b070301000003040708090a070301010303040607080605050201020203030304020204020000000101010101010101⟩
def a236 : Packed := ⟨(-775,-247),.south,0x60502020100000d0e0f0d0a070504010000000f0e0f0e000503000000090d0c0d0e0a0705020100090a0a0c0a0b0b07030100000406090a0c0c0703010103040607090b0806050201020304030305040405020000000101010202020201⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRLRRLLR.blank_if_entry
