import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLRRLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨585,828,10,11⟩,0x3fcffbffffffefcbe0f81f03c060,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 3702905863
def period : Nat := 336

def a0 : Packed := ⟨(586,833),.east,0x4040202000000000002050a0906040100000405060a000f09000000040a090a00000000000002080f0000000000000002050e000000000000000004080f0000000000000001060a0000000000000001020000000000⟩
def a64 : Packed := ⟨(592,833),.west,0x4040202000000000002050d0d07040100000405060e04100a000001050e0d0b000001000001040d130000000000000003070f0000000000000001060a100000000000000104090b0000000000000003040000000000⟩
def a128 : Packed := ⟨(590,837),.west,0x20101010000000000010307070503000000030406090f0f08040100030908080f04100a000002070e0e0c000001000002050e140000000000000004080f0000000000000001060a100000000000000104090b0000000000000003040000000000⟩
def a192 : Packed := ⟨(590,831),.west,0x4040202000000000002050d0d07040101000405060e14100a060200040a0a0b1004110b00000209100f0d000001000002060f140000000000000004090f0000000000000001060a100000000000000104090b0000000000000003040000000000⟩
def a256 : Packed := ⟨(588,837),.west,0x10101010000000000000106060402000000010103060e0e07040101010606060e14100a060201060e0d0b1004110b0001040d130f0d000001000003070f1400000000000001060a100000000000000102080e1200000000000001050c0d0000000000000003040000000000⟩
def a320 : Packed := ⟨(592,837),.west,0x303010100000000000204090805030000000405060a100f08040101040a090a1014100a060202080f0f0d1004110b0002050e140f0d000001000004080f1400000000000001060a100000000000000102080e1200000000000001050c0d0000000000000003040000000000⟩
def a336 : Packed := ⟨(588,835),.east,0x4040202000000000002050a0906040101000405060a100f09060201040a090a1014100b060202080f0f0d1004110b0002050e140f0d000001000004080f1400000000000001060a100000000000000102080e1200000000000001050c0d0000000000000003040000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a336 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a336 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a336 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLRRLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRRLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRRLLLRLL.blank_if_entry
