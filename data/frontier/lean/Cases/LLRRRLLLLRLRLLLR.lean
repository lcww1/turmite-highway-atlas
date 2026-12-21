import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-440,-1474,8,11⟩,0x2070f8fc7e7f7f3f1f1f0f,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 8587736985
def period : Nat := 220

def a0 : Packed := ⟨(-435,-1464),.west,0x10000000000000f05010000000009080e04010000000208060a02010000000f020d0401000000070b0b0501000000030608050100000000020404010000000000010101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-437,-1472),.east,0x2000000000000100601000000000a090e04010000000309070c030100000012071308010000000a0f0f0801000000040709060201000000030506040100000000010204010000000000000101000000000000000000⟩
def a128 : Packed := ⟨(-437,-1470),.west,0x2000000000000100702000000000a09100601000000030a090e04010000001309170b020100000a10140e0401000004070c0b0602000000030608060200000000020404010000000001010101000000000000000000⟩
def a192 : Packed := ⟨(-439,-1474),.east,0x2000000000000100702000000000a09100601000000030a090e04010000001309170c030100000a12171308020100040a0f100b0401000004070b0a0401000000030607040100000001010203010000000000000001⟩
def a220 : Packed := ⟨(-437,-1466),.west,0x2000000000000100702000000000a09100701000000030a090f05010000001309180e040100000a1218160a020100040a0f120d0401000004070b0b0501000000030608050100000001020404010000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLLR.blank_if_entry
