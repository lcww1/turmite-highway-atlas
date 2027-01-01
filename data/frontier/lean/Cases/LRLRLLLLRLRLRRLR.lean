import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-735,2440,13,11⟩,0x7fcffe7ff7ffbffcffeffeffe77e3301000,⟨[.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 29041257617
def period : Nat := 224

def a0 : Packed := ⟨(-723,2440),.west,0x10100000000000100000000010303010000000003020201010403030401000000000705030406040404010000000708080a05050804010000000b0c06080d090a0902000000000b0c0c00080e0b060200000000070800000c0c000000000000000c000000000000000000000000⟩
def a64 : Packed := ⟨(-727,2444),.west,0x10100000000000000000000000203010000010100000000000201030401010303010000000004030606040603030401000000000a0b06060804040401000000080a0b0b05050804010000000c0d06080d090a0902000000000c0d0c00080e0b060200000000080900000c0c000000000000000d000000000000000000000000⟩
def a128 : Packed := ⟨(-733,2446),.west,0x10100000000000000000000000203010000010100000000000201030401010303010000000004030606060803030501000000000a0b06080c06060702000000080a0b0c06080c08050200000c0d06080f0b0c0c05030100000c0d0c000a100c070301000000080900000d0d000000000000000d000000000000000000000000⟩
def a192 : Packed := ⟨(-731,2448),.east,0x10100000000010100000000010303010000000203010000010303030401000201030401010305040404010004030606060904050804010000000a0b06080d090a0902000000080a0b0c06080e0b060200000c0d06080f0b0c0c05030100000c0d0c000a100c070301000000080900000d0d000000000000000d000000000000000000000000⟩
def a224 : Packed := ⟨(-725,2442),.west,0x10100000000010100000000010303010000000203020201010403030401000201040705030406040404010004040708080a05050804010000000b0c06080d090a0902000000080b0c0c06080e0b060200000c0e07080f0b0c0c05030100000c0e0c000a100c070301000000080900000d0d000000000000000d000000000000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLR
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRLRLRRLR.blank_if_entry
