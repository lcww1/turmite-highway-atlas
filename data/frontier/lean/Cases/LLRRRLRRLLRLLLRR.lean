import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1517,-832,11,10⟩,0xec3f8ff9ffffffffffdff3fe7f8,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 14360654625
def period : Nat := 284

def a0 : Packed := ⟨(1517,-826),.east,0x107000b0c00000000000001070a090a000000000001020708080c0a000000000104070607090b0f0e00000103060807090e0d09000001030606070a0a08040000010404040505050300000001010101010101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1525,-830),.west,0x107000c0d00000000000001080b0b0c00000000000102080b0b0e0b00000000010407080a0a0c100f000001030608080b0f0e0a000001030606080c0b08040000020606060605050300000103040404020101000000010101010101000000000000000000000000000000⟩
def a128 : Packed := ⟨(1523,-824),.west,0x10308000c0d000000000103070b0b0b0c000000000105070a0b0b0e0b00000001050707080a0a0c100f000105060608080b0f0e0a000206060606080c0b08040002060806060605050300000104040404020101000000010101010101000000000000000000000000000000⟩
def a192 : Packed := ⟨(1519,-828),.east,0x10308000c0d000000000103070c0b0b0c000000000105070b0c0b0e0b00000001050708090a0a0c100f000105060709080b0f0f0b000206060607090e0d0a050002060806070a0a080400000206060607060503000000020303030302010100000000000000000000000000⟩
def a256 : Packed := ⟨(1525,-826),.east,0x10308000c0d000000000104080c0b0b0c000000000107090b0c0b0e0b000000010609080a0c0b0c100f01020607070b0a0c100f0b0104070606080b0f0e0a050103060806080d0c080400010306060608080603000001040404040404020100000101010101010101000000⟩
def a284 : Packed := ⟨(1519,-828),.east,0x10308000c0d000000000104080c0b0b0c000000000107090b0c0b0e0b00000001070a090a0c0b0c100f01020708080c0a0c100f0b0104070607090b0f0e0b050103060807090e0d09050001030606070a0a0804000001040404050505030100000101010101010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRLLLRR.blank_if_entry
