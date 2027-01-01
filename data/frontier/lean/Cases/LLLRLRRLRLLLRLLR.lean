import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1375,-1561,14,9⟩,0x7007c03fe0ffc1ffe7ffc7ff1ffc1ff,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 21113696295
def period : Nat := 248

def a0 : Packed := ⟨(-1362,-1555),.west,0xd0c0f0000000000000000000f0c080c0c0000000000000000070706080a0a0a0d0a000000000003030508060508080b090000000000000303020407070609070200000000000000030303040506020000000000000000000002020202000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1366,-1559),.east,0xd0c0f000000000000000000100d080c0c00000000000000000809090b0c0b0b0f0c00000000000404070c0906090a0d0a000000000000030504050807070a070200000000000103070504050506020000000000000203010102020202000000000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1372,-1559),.east,0xe0e10000000000000000000100d0a110f00000000000000000809090f110d0c0f0c00000000000404080f0b070c0c0d0a000000000002060604060a09080b080200000002020204070504060607030000000000000303010102020203000000000000000000000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-1374,-1559),.west,0xe0e10000000000000000000100d0a110f00000000000000000809090f110d0c0f0c00000000000404080f0b070c0c0f0c000000000002060604060a0a0a0d0a050200000202020407050508080b080200000000000303010306060607020000000000000000020202020202000000000000000000000000000000⟩
def a248 : Packed := ⟨(-1364,-1557),.west,0xe0e10000000000000000000100d0a110f00000000000000000809090f110d0c0f0c00000000000404080f0c080c0c0f0c000000000003070706080a0a0a0d0a050200000303030508060508080b090502000000000303020407070609070200000000000000030303040506020000000000000000000002020202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a248 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a248 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a248 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLRLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLLLRLLR.blank_if_entry
