import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLLLLRRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-370,-189,12,9⟩,0x600f87f8dfeffffffffffff7ff,⟨[.left,.right,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 174291050
def period : Nat := 236

def a0 : Packed := ⟨(-361,-183),.south,0x4040000000000000000000a07050200000000000d000e0b090301020000000407000f0b070403030100000305070a0905040401000000030202040401010100000000010000010100000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-365,-185),.north,0x4040000000000000000000a07050200000000000e010e0b0a040102000000050800100d090503030100000406080b0c09050401000000050403050606040100000000040301020303010000000000010302000101000000000000000101000000000000000000⟩
def a128 : Packed := ⟨(-363,-183),.south,0x5050000000000000000000b08060401000000000e010e0c0c060303000000050800110e0b0905030100000406080d0e0b090702000000050404070909050302000000040303040404010101000000010303010101000000000000000101000000000000000000⟩
def a192 : Packed := ⟨(-367,-187),.south,0x5050000000000000000000b09070401000000000e010e0d0e070303000000050800110f0c0905030100000406080d0f0d0a0702000000050404070a0d0a0604020100040303040508080503030100010303010104040101010000000101000001010000000000⟩
def a236 : Packed := ⟨(-363,-185),.south,0x5050000000000000000000b09070401000000000e010f0e0e07040400000005080012110d0a07050200000406080d100e0b0903010201050404070c0f0b070403030104030305070a090504040100010303020204040101010000000101000001010000000000⟩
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
end TurmiteLean.Highways.Frontier.LRLRRLLLLRRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLLLRRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLLLRRLRRRL.blank_if_entry
