import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨765,328,11,9⟩,0x300781fc7f9fffffdff3fe7f8,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 801311465
def period : Nat := 208

def a0 : Packed := ⟨(765,334),.east,0x2030500000000000000000204080b0a0000000e0000020506060600000c0b00000202020202080c09050000000000000207080400000000000000020303000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(773,332),.east,0x20200000000000000000002050506000000000000000103060a0b0a0000000f0001030607060600000e0d00020504030302080e0c0600020201010103080a0500000000000002050403000000000000000202000000000000000000000000000000⟩
def a128 : Packed := ⟨(769,330),.west,0x20200000000000000000002050506000000000000000103060a0b0a0000000f0001040909060600000e0d00020709070303090e0c06000204040405080b0a05000000010101060a0804000000000000000204030100000000000000000101000000⟩
def a192 : Packed := ⟨(771,332),.east,0x20200000000000000000002050506000000000000000204060a0b0a0000000f0203050a0a070600000e0d0204080b090503090e0c06020506060606080b0a05000202020202080c0804000000000000020708040100000000000002030302000000⟩
def a208 : Packed := ⟨(767,332),.east,0x20200000000000000000002050506000000000000000204060a0c0b0000000f0203050a0b090700000e0d0204080b0a0604090e0d06020506060606090c0b06000202020202080c0905000000000000020708040100000000000002030302000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRL.blank_if_entry
