import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRLRLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨382,73,10,10⟩,0xffbfeffbfeffffffe3f8ffbe6,⟨[.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(4,0)⟩
def clock : Nat := 130433989
def period : Nat := 296

def a0 : Packed := ⟨(383,74),.east,0x202000000000000000003060400000000000000050a0a00000000000001040a0f0d00000000000103080e0e00000000000207000000000000000205060000000000000002040301020000000000000000000000⟩
def a64 : Packed := ⟨(387,80),.west,0x202000000000002010003060400000000020402050a0a00000000000407060a0f0d00000000050805080e0e00000000050808000000000000000308080000000000000002040403040000000000000000020200⟩
def a128 : Packed := ⟨(383,78),.east,0x2020000000000020200030502000000000306040205070400000003070703070c0a00000002040608070b100e00000001070905080f0f00000000050808000000000000000308080000000000000002040403040000000000000000020200⟩
def a192 : Packed := ⟨(387,76),.west,0x20303020000000202000307060200000003060402070a050000000307070309100c0000000205090b0b0e110e000002050a0c08090f0f00000203050808000000000000000308080000000000000002040403040000000000000000020200⟩
def a256 : Packed := ⟨(385,76),.west,0x20303020000000202000307060200000003060402070a05000000050a0a0509100c000001040a0f0d0b0e110e000103080e0d08090f0f00020607080908000000000204040508080000000000010102040403040000000000000000020200⟩
def a296 : Packed := ⟨(387,74),.east,0x20303020000000202000307060200000003060402070a05000000050a0a0509100c000001040a0f0d0b0e110e000103080e0e09090f0f0002070a0c0b0900000002050607090a080000000204030102050403040000010100000000020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a296 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a296 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a296 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRLRLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRLRLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRLRLRLLRRL.blank_if_entry
