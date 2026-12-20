import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨98,604,11,11⟩,0x1ffbff7ffffffffffffcff1701f0360,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 583870599
def period : Nat := 236

def a0 : Packed := ⟨(98,611),.east,0x101010101000000000000010302020300000101010101020302030000010303030302020404000001020507070705000000000102080c0a0a000000000001030700000000000000000101040700000000000000000004080000000000⟩
def a64 : Packed := ⟨(106,605),.east,0x101010303000000000000010404040500000102020202050602030000030505050404030404000003050708070705000000000305090c0a0a000000000003070900000000000000000104070800000000000000000005090000000000⟩
def a128 : Packed := ⟨(106,609),.west,0x101010303000101000000010404040500010304040404060602030001050908080807040404000104070a0a0a0a060000000003060b0d0b0b000000000004080900000000000000010304070800000000000001010005090000000000⟩
def a192 : Packed := ⟨(106,611),.east,0x101010100000000000000010302020403000101020202020404060700010406070705060605060001070b0a0a0a080506050001060a0b0b0b0b070000000004070b0d0b0b000000000004080900000000000000010304070800000000000001010005090000000000⟩
def a236 : Packed := ⟨(100,613),.east,0x101010101010000000000010302020302000101010101020302030503010303030302020404060701020507070705060605060102080c0a0a0a080506050103070a0b0b0b0b070000010104070b0d0b0b000000000004080900000000000000010304070800000000000001010005090000000000⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLL.blank_if_entry
