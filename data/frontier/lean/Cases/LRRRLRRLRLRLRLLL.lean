import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1745,948,9,11⟩,0x7e3fdfeff7f3edf6fe7f5fe06,⟨[.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 14296311597
def period : Nat := 204

def a0 : Packed := ⟨(1745,950),.east,0x10101010000000000010302020500000000010203040000000001050600060400000002060a000304000000020507090700000000030606080b0003000003070807080a070000000000000b0d00⟩
def a64 : Packed := ⟨(1751,952),.east,0x10101010000000000010302020500000103030203040000000306070600060400000305070a0003040000010406080a070000000005090b0d0c00040000040a0c0b0a0b080000000000000c0e00⟩
def a128 : Packed := ⟨(1751,954),.east,0x1010104040100000001030406070300010101040603040700010304050303040000010406070600060400010406070a0003040001030506080a070000010105090b0d0c00040000040a0c0b0a0b080000000000000c0e00⟩
def a192 : Packed := ⟨(1749,958),.west,0x10101000000000000010302010404010000010203040607030001050605060304070002060a080303040000020507090700060400030606080b0003040003070807080a070000010509090b0d0c00040001050a0c0b0a0b080000000000000c0e00⟩
def a204 : Packed := ⟨(1747,952),.east,0x10101010000000000010302020504010000010203040708030001050605060405070002060a080304050000020507090700070500030606080b0003050003070807080a070000010509090b0d0c00040001050a0c0b0a0b080000000000000c0e00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRRLRLRLRLLL.blank_if_entry
