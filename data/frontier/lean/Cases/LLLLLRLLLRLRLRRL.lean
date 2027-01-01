import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLLRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3519,1357,11,11⟩,0x601c7feffdffdffbff3fe3fc3f83f,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 51483410178
def period : Nat := 340

def a0 : Packed := ⟨(-3511,1365),.south,0x7040000000004050606000b06010000000c010305040e0701000000090b0e0f03020b040000000007080b0c010f0601000000030305080a0e08010000000000000406080a040000000000000003030404000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-3517,1361),.south,0x7040000000005070706000b06010000000e040405040e07010000000a0c111204030b0400000000090b0e0f031007020000000507080b0c100a010000000003030507090b040000000000000003030404000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-3515,1363),.north,0x7040000000005070706000b06010000000e040405040e07010000000a0c111204030b0400000000090b0e0f03110a040000000507080b0c110f0702000000030305080a0e09020000000000000406080a040000000000000003030404000000000000000000000000⟩
def a192 : Packed := ⟨(-3513,1359),.south,0x4040000000000000000090a0400000005070807010e08010000000e050707061007010000000a0e141405040c04000000000a0c0f1003110a040000000507080c0d110f0702000000030508090a0e09020000000002020406080a040000000000000003030404000000000000000000000000⟩
def a256 : Packed := ⟨(-3519,1357),.south,0x4040000000000000000090a0400000005070807010e08010000000e050707061007010000000a0e141405040c04000000000a0c111204120a0400000005090b0e0f131009040000000507080b0c100e060100000003030507090e080100000000000003030507020000000000000000000101⟩
def a320 : Packed := ⟨(-3517,1363),.north,0x4040000000000000000090a0400000005070807010e08010000000e050707061108050400000a0e141405050f0a040000000a0c111204140e0600000005090b0e0f13120b040000000507080b0c110f0601000000030305080a0e08010000000000000406080a040000000000000003030404⟩
def a340 : Packed := ⟨(-3513,1363),.south,0x4040000000000000000090a0400000005070807010e09020000000e05070807110a070400000a0e14150606100b060100000a0c111305140e0701000005090b0e0f13120b040000000507080b0c110f0601000000030305080a0e08010000000000000406080a040000000000000003030404⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a340 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a340 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a340 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLLLRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLLRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLLRLRLRRL.blank_if_entry
