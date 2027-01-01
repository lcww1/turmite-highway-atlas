import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-635,2321,13,12⟩,0xff9ffcffefff7ff9ffdffdffcffc7f82f00380,⟨[.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 19623818757
def period : Nat := 256

def a0 : Packed := ⟨(-623,2322),.west,0x10100000000000100000000010303010000000003020201010403030401000000000705030406040404010000000708080a05050804010000000b0c06080d090a0902000000000b0c0c06080e0b06020000000007080f0b0c0c050300000000000c000b010e07000000000000000000000f070300000000000000⟩
def a64 : Packed := ⟨(-627,2326),.west,0x10100000000000000000000000203010000010100000000000201030401010303010000000004030606040603030401000000000a0b06060804040401000000080a0b0b05050804010000000c0d06080d090a0902000000000c0d0c06080e0b06020000000008090f0b0c0c050300000000000d000b010e07000000000000000000000f070300000000000000⟩
def a128 : Packed := ⟨(-629,2326),.east,0x10100000000000000000000000203010000010100000000000201030401010303010000000004030606060803030401000000000a0b06080b05040401000000080a0b0c06070a04010000000c0d06080f0b0c0b02000000000c0d0c080b110e0702000000000809100e0f0f070300000000000d000c04120900000000000000000000110a0400000000000000⟩
def a192 : Packed := ⟨(-635,2330),.west,0x10100000000000000000000000203010000010100000100000201030401010303020302000004030606060904040704010000000a0b06080d090a0902000000080a0b0c06080e0b060200000c0d06080f0b0c0c05030100000c0d0c080b110e0703010000000809100e0f0f070300000000000d000c04120900000000000000000000110a0400000000000000⟩
def a256 : Packed := ⟨(-625,2324),.west,0x10100000000010100000000010303010000000203020201010403030401000201040705030406040404010004040708080a05050804010000000b0c06080d090a0902000000080b0c0c06080e0b060200000c0e07080f0b0c0c05030100000c0e0c080b110e0703010000000809100e0f0f070300000000000d000c04120900000000000000000000110a0400000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLL.blank_if_entry
