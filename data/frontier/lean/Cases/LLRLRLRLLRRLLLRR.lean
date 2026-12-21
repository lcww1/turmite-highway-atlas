import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1186,-573,9,11⟩,0x767fe7f7fbf1f8fc7e3f1f8,⟨[.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 4360715571
def period : Nat := 264

def a0 : Packed := ⟨(1186,-563),.west,0xb000000060a00000f00000000060a090a010000000104070a0c000000000103050d02000000000005090e000000000000060c0e000000000002060808000000000002020101000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1192,-567),.west,0xc000000060a00001001000203070b0a0b0200000306090b0d0f0100000305070910040100000202050a0f000000000000060c0e000000000002060808000000000002020101000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1190,-571),.west,0xc000000060a00001001000203070b0a0b0200000306090b0d0f0100000306070910040100000203070b0f0000000002020a110f0000000002050c0f0a000000000205080602000000000202020200000000000000000000000000⟩
def a192 : Packed := ⟨(1192,-567),.west,0xc020200060a00001001020504070b0a0b0200000508090b0d0f0100000507070910040100010303070b0f0000000103030b110f0000000004070d100a0000000004090b0802000000020505050502000000020200000202000000⟩
def a256 : Packed := ⟨(1192,-567),.east,0xc020200070b00001001020606090d0b0b020000060a0b0c0e100100000609080911050100010406090c100000000103050d12100000000005090e110b00000000060c0e0a02000000020608080602000000020201010202000000⟩
def a264 : Packed := ⟨(1188,-565),.west,0xc020200070b00001001020606090d0c0b020000060a0b0d0f10010000060a090a110501000104070a0c100000000103050d12100000000005090e110b00000000060c0e0a02000000020608080602000000020201010202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a264 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a264 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a264 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLLRRLLLRR.blank_if_entry
