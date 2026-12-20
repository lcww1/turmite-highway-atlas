import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLRLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨417,403,15,9⟩,0x7ffcffffffffffffffcfffcfff8ffe036c,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 393740145
def period : Nat := 280

def a0 : Packed := ⟨(419,404),.east,0x10101010000000000000000000000010302020400000101010101010101010203000000000103030303030303060707070000000004070605040404080b0a090000000003090a07050404060a0d000000000000000a0a000606000a0c0000⟩
def a64 : Packed := ⟨(425,406),.east,0x101010100000000000000000000000103020204000001010101010202030302030000000001030303030404080b08080800000000040706060606090c0c0c0a0000000003090c0a070707070b0f000000000000000c0c000707000b0d0000⟩
def a128 : Packed := ⟨(419,410),.east,0x101010203010000000000000000000103020305020001010101010101010102030203050001030303030303040503020300000001030404040404060a0b080808000001010407060606070a0c0c0c0a0000000003090c0a070707070b0f000000000000000c0c000707000b0d0000⟩
def a192 : Packed := ⟨(429,406),.east,0x101010303010000000000000000000103030405020001020202020202030303040203050003060605040404060704020300000003070907050404060a0b08080800000104090a070606070a0c0c0c0a00000001050a0c0a070707070b0f000000000000000c0c000707000b0d0000⟩
def a256 : Packed := ⟨(419,408),.east,0x10101010000000000000000000000010302020403010101010101010101010203030506020103030303030303060706050204050004070605040404080b08040300000003090a07050404060a0c090808000001050a0a070606070a0c0c0c0a00000001050a0c0a070707070b0f000000000000000c0c000707000b0d0000⟩
def a280 : Packed := ⟨(421,406),.east,0x10101010000000000000000000000010302020403010101010101010101010203030506020103030303030303060707070404050004070605040404080b0a090600000003090a07050404060a0d0d0a08000001050a0a070606070a0c0d0d0a00000001050a0c0a070707070b0f000000000000000c0c000707000b0d0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRLRLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLRLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLRLLLRRL.blank_if_entry
