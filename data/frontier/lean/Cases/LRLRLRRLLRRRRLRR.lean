import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-183,894,10,9⟩,0x3fcffbfeffbfeffff8fe0f0,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 343785310
def period : Nat := 192

def a0 : Packed := ⟨(-183,897),.north,0x10100000100000000010404010103000000010303040404030000000102020408080405000000000409090000000000000105070900000000000103030300000000⟩
def a64 : Packed := ⟨(-177,901),.north,0x10100000101000000000304010002030000000002060603040500000001040507070705000001030305070909050600010201060b090000000000000206070900000000000103030300000000⟩
def a128 : Packed := ⟨(-181,899),.north,0x101000000000000000104040100000101000103030404010002030001020102060603040500000002060607080906000001040506080a0a060601030302080d0a0000000102010409090a00000000000204040400000000⟩
def a192 : Packed := ⟨(-181,899),.north,0x101000001010000000104040101030301000103030404040303040001020204080804050600000004090909090a060000010507090b0b0a0606010303030a110d00000001020104090c0d00000000000204040400000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a192 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a192 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLRR
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRLRR.blank_if_entry
