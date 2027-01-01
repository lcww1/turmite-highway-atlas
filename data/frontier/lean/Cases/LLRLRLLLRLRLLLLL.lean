import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLLRLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨53,48,7,12⟩,0xf9ffffffffff7cfdf9f18,⟨[.left,.left,.right,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 17713799303
def period : Nat := 292

def a0 : Packed := ⟨(54,49),.east,0x20200000000000205040000000001060a0000000205080a00000104090a000000010406000000000003060c0000000003090a00000001050c0b0000000105000000⟩
def a64 : Packed := ⟨(56,51),.west,0x20200000000000205040000020303070a000002090c0a0a000002090e0b000000030606000000000305070d00000002060c0c00000001070e0c0000000105000000⟩
def a128 : Packed := ⟨(56,57),.east,0x101000000000001040200000202010305040002060503070a0001040a0c0a0a000103090e0b000002050606000000020607070d000001070c0e0c000001050c100c0000000206000000⟩
def a192 : Packed := ⟨(58,55),.east,0x20303020000000307070300020305080805000207080b0d0b0001040a100f0b000103090e0b000002050606000000020607070d000001070c0e0c000001050c100c0000000206000000⟩
def a256 : Packed := ⟨(58,53),.east,0x20200000000000205040302000001060a0803000205080a0b070104090a0b0f0d0104060c120f0b0002060c100b000002070806000000020607070d000001070c0e0c000001050c100c0000000206000000⟩
def a292 : Packed := ⟨(56,51),.east,0x20200000000000205040302000001060a0803000205080a0b070104090a0b0f0d0104060c120f0b0003060c100b000003090a07000001050c0b080d0001050c0e0e0c000002060c100c0000000206000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLLRLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLLRLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLLRLRLLLLL.blank_if_entry
