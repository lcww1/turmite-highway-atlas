import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1896,1745,15,8⟩,0xfff9ffffffffffefffdfc01f001e00,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.right,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 16442928541
def period : Nat := 212

def a0 : Packed := ⟨(1897,1748),.east,0x20303020000000000000000020200030706020001010200000002050604010509050403030400000002050709060000000000000000000000020609000000000000000000000000010509000000000000000000⟩
def a64 : Packed := ⟨(1907,1748),.east,0x202000000000000000000000000000305030302020201010000000002030104080703030504040000000205080501060a06050505050000000206090a06000000000000000000000105090a00000000000000000000000103070a000000000000000000⟩
def a128 : Packed := ⟨(1909,1750),.east,0x202000000000000000000000000000305020000000000000000000003030104070403020202010100000004080501060a07030305040400000004090a0602070a060505050500000105090a0b070000000000000000000103070a0a00000000000000000000000103070a000000000000000000⟩
def a192 : Packed := ⟨(1899,1750),.east,0x203030200000000000000000202000307060200010101010000020506040105090504030303020100020507090602070b08030305040400000206090b0702070a060505050500000105090a0b070000000000000000000103070a0a00000000000000000000000103070a000000000000000000⟩
def a212 : Packed := ⟨(1899,1750),.east,0x203030200000000000000000202000307060200010102030302020506040105090504030304050502020507090602070b08030305050500000206090b0702070a060505050500000105090a0b070000000000000000000103070a0a00000000000000000000000103070a000000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRLR.blank_if_entry
