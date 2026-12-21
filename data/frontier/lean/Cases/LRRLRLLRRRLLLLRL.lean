import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨943,540,11,10⟩,0x3fe7ffffffffff7f8ffcffbe06c0,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 2788007767
def period : Nat := 236

def a0 : Packed := ⟨(944,543),.east,0x101010100000000000000010302020400000101010101020404000000010405050504000000000001070a08080807040000000105080a0a0a0a060000000003060000000000000000000408000000000000⟩
def a64 : Packed := ⟨(944,547),.west,0x101010100000000000000010302020100000101010101020302020400010303030302020404000001020507070705000000000102080c0a0a0a080500000103070a0b0b0b0b070000010104070000000000000000000408000000000000⟩
def a128 : Packed := ⟨(950,541),.east,0x101010303010000000000010404040502000102020202050602030500030505050404030404000003050708070705000000000204090c0a0a0a080500000205080a0b0b0b0b070000010306080000000000000000000509000000000000⟩
def a192 : Packed := ⟨(950,543),.east,0x10101030301010100000001040404050201030404040406060203050004080808080704040400000306090a0a0a060000000003060a0d0b0b0a080500000408090a0b0b0b0b070001030407080000000000000101000509000000000000⟩
def a236 : Packed := ⟨(946,545),.east,0x101010100000000000000010302020403010101010101020404060702010405050504060605060501070a08080807040605000105080a0a0a0a060000000003060b0d0b0b0a080500000408090a0b0b0b0b070001030407080000000000000101000509000000000000⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLRL.blank_if_entry
