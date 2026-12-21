import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨617,366,9,9⟩,0x1f8ff7fbfdffffff81c0c,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1400848159
def period : Nat := 192

def a0 : Packed := ⟨(618,367),.east,0x20203030000000002060907040200000002080a0905060a00000104080b0d0a0800000104080b0d0c000000000000060a0d00000000000005090000⟩
def a64 : Packed := ⟨(624,369),.east,0x2020101020200000002060404060200000003090c090502000000040a0d0c05060a00000205090c0f0b0800000104080b100f000000000000070c0f000000000000060a0000⟩
def a128 : Packed := ⟨(624,369),.west,0x30301010303000003060805050803000003080b0d0a0603000003080b0d0c06080b010405060a0d100c0901010205090c100f000000000000070c0f000000000000060a0000⟩
def a192 : Packed := ⟨(620,369),.east,0x20203030000000002060907040203030002080a0905060a04000104080b0d0a0805000104080b0d0c07090b020605060a0d110c0902020205090c100f000000000000070c0f000000000000060a0000⟩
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
end TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLRLLRLRL.blank_if_entry
