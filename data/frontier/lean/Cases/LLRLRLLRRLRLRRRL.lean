import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRLRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1652,-586,12,8⟩,0x1ff6ff7ff3ff3ffffefde3c0,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 9747692990
def period : Nat := 288

def a0 : Packed := ⟨(-1641,-585),.north,0x2030302020200000000000003060608090501000000000005080b0f0e09050200000409090c0203000b06020000060a0d01030300090300000000000304020f000000000000⟩
def a64 : Packed := ⟨(-1647,-583),.south,0x2020000010102020000000002050404030406020000000000040908080b07010000000000060a0c0f0e0905020000050c0b0c0203000b06020000080d0f030504000903000000000004060410000000000000⟩
def a128 : Packed := ⟨(-1649,-583),.south,0x2020000020202020000000002050404050709050100000000040908090d0d090502000000060a0c0f110e09060200050c0b0c0203020e07020000080d0f030504000a04000000000004060410000000000000⟩
def a192 : Packed := ⟨(-1649,-581),.north,0x202020202020000000202000205050707020000000205040406090d0902000000000409080a0f100c0602000000060a0c1012110c060200050c0b0c0203020f08020000080d0f030504000a04000000000004060410000000000000⟩
def a256 : Packed := ⟨(-1649,-581),.north,0x202020202020000000202000205050709050100000205040406090d0d09050200000409080a0f11100b06020000060a0c1012120f090300050c0b0c0203020f0a070300080d0f030504000a05030200000004060410000000000000⟩
def a288 : Packed := ⟨(-1643,-583),.north,0x2030302020200000002020003060608090501000002050405080b0f0e09050200000409090c1213100b06020000060a0d1113130f090300050c0c0d0304020f0a070300080d0f040604000a05030200000004060410000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a288 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a288 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a288 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRRLRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLRLRRRL.blank_if_entry
