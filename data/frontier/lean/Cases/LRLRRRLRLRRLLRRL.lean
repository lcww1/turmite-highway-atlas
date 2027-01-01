import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRLRLRRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-374,3061,11,12⟩,0xffdffbff7ff7fe7f0fe0fc1f83f03c078,⟨[.left,.right,.left,.right,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left],by decide⟩,(1,3)⟩
def clock : Nat := 71743466830
def period : Nat := 302

def a0 : Packed := ⟨(-369,3061),.north,0x1010000000000000000010404010101010100000003030505050504000000000303030a0a05040000000000040a0d0906040000000000050b0e0a0a0a00000000000506090f0d0a000000000000050e020d000000000000000600050f000000⟩
def a64 : Packed := ⟨(-371,3067),.north,0x1010000000000000000010404010101010100000003030505060604000000000303030a0b08060000000000040a0d0908060000000000050d110c0b0a000000000005090f140f0a000000000000071309110000000000000007030911000000⟩
def a128 : Packed := ⟨(-369,3067),.south,0x10101010000000000000103030404010000000001040303040404010000010406030304040401000003030505070906000000000303030a0b08060000000000040a0d0908060000000000050d110c0b0a000000000005090f140f0a000000000000071309110000000000000007030911000000⟩
def a192 : Packed := ⟨(-371,3067),.north,0x1010101000000000000010303040401000000000106050304040401000001060a060404040401000003050908080906000000000303050c0d0a060000000000040b100d0a060000000000050e140f0d0b0000000000050a1116110b00000000000008140a120000000000000007030911000000⟩
def a256 : Packed := ⟨(-369,3069),.south,0x10100000000000000000104040101010101000001030304040505040401000102010208080504040401000002080c080504040401000005090b08090a06000000000505050c0d0a060000000000040b100d0a060000000000050e140f0d0b0000000000050a1116110b00000000000008140a120000000000000007030911000000⟩
def a302 : Packed := ⟨(-368,3064),.north,0x1010000000000000000010404010101010100000103030505050504040100010303030a0a05040404010001040a0d0906040404010000050b0e0a0a0a06000000000506090f0d0a060000000000050e120d0a0600000000000610150f0d0b0000000000060b1116110b00000000000008140a120000000000000007030911000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a302 46 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a302 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a302 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRLRLRRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLRLRRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLRLRRLLRRL.blank_if_entry
