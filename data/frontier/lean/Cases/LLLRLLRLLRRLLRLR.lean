import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLRRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2573,2325,13,9⟩,0x7ff3ffffffffefff3ff83fc1fc030,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 95326296769
def period : Nat := 344

def a0 : Packed := ⟨(-2563,2328),.west,0x30300000000000000000304050703000000000000000005080a09030101030300000000000f0b07070406090300000000000000000a0b0a090300000000000000000f0f090908030000000000000000000b0b00000000⟩
def a64 : Packed := ⟨(-2567,2328),.east,0x303030300000000000000000003070703000000000000000304060b07010000000000000005090b0e09020103030000000000100b090a0507090300000000000000000b0d0b090300000000000000001010090908030000000000000000000b0b00000000⟩
def a128 : Packed := ⟨(-2571,2326),.west,0x303030300000000000000000003070703000000000000000304060b07010101030300000005090b0e0a040406070300000000100b090b090c0c0401000000000000000b11100b05010000000000000010120c0b0a030000000000000000000c0c00000000⟩
def a192 : Packed := ⟨(-2565,2330),.west,0x304040300000000000000000004080804000000000000000304080c07020403030300000005090c0f0a05090a070300000000100b090c0b0e0e0703000000000000000c12100b09080300000000000010120c0b0b080300000000000000000c0c00000000⟩
def a256 : Packed := ⟨(-2569,2326),.east,0x30300000000000000000304050703000000000000000004080a09030101030300000304080d0a070704040703000005090c100c06090a070401000000100b090c0b0e0e0704010000000000000c12100b0a090300000000000010120c0b0c080300000000000000000c0c00000000⟩
def a320 : Packed := ⟨(-2561,2330),.east,0x30300000000000000000304050703000000000000000004080a09030101030300000404090f0b0707040609030000060a0e120d070a0b0a0903000000110c090c0c0f0f0909080300000000000c12100c0b0b0803000000000010120c0c0c080300000000000000000c0c00000000⟩
def a344 : Packed := ⟨(-2565,2330),.west,0x30300000000000000000304050703000000000003030105080a090301010303000307060b0f0b0707040609030000060c10120d070a0b0a0903000000120d090c0c0f0f0909080300000000000c12100c0b0b0803000000000010120c0c0c080300000000000000000c0c00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a344 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a344 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a344 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLRRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRRLLRLR.blank_if_entry
