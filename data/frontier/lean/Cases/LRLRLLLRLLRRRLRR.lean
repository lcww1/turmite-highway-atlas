import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLRLLRRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨470,-141,12,11⟩,0xff0ff8ffcffcffcffeffffff7ee3f00c0,⟨[.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right,.right,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 199121752
def period : Nat := 236

def a0 : Packed := ⟨(474,-140),.north,0x1010000000000000000000104050302010100000000010303050908040300000000010303040b0d09070500000000010406050a0e0b0704000000000104050800010c0900000000010407000b000200000000010303020700000000000000000303000000000000⟩
def a64 : Packed := ⟨(474,-136),.north,0x1010000000000000000000104050302010100000000010303050908040300000000010303050e100b0906000000000104070b10120e08050000000001070a0a03040d0a0000000001070a000c020300000000010303030800000000000000000303000000000000⟩
def a128 : Packed := ⟨(476,-136),.north,0x101000001010000000000000203020203030100000000000206070707050300000000010304070b0b070400000000010304060e110c0906000000010306080b10120e08050000010202070a0a03040d0a0000000001070a000c020300000000010303030800000000000000000303000000000000⟩
def a192 : Packed := ⟨(476,-134),.south,0x1010000000000000000000104050302010101000000010303050908040303010000010201030a0b0807050300000000020404090d0b0704000000000103040810110c0906000000010306080b10120e08050000010202070a0a03040d0a0000000001070a000c020300000000010303030800000000000000000303000000000000⟩
def a236 : Packed := ⟨(476,-138),.north,0x1010000000000000000000104050302010101000000010303050908040303010000010303040b0d09070503000000010406050a0e0b0704000000000104050810110c0906000000010407080b10120e08050001030302070a0a03040d0a0001030303080a000c020300000001040604030800000000000000000404000000000000⟩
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
end TurmiteLean.Highways.Frontier.LRLRLLLRLLRRRLRR
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLRLLRRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLRLLRRRLRR.blank_if_entry
