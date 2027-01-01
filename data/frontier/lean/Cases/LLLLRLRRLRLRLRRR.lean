import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRRLRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2154,-1594,10,10⟩,0x603e1fdffffffffffff7fcff,⟨[.left,.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 65262939989
def period : Nat := 288

def a0 : Packed := ⟨(-2145,-1590),.west,0x90400000000000000090c07020000000000090206070200000002000c060002020000080b000c0501000000000607090b05010000000002040506070200000000000002020202000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-2149,-1588),.east,0xa0500000000000000090e090200000000000903080a0400000004020d070104040000090e040e06020000000007080b0e080200000000020406090b0400000000000003030404000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-2149,-1592),.east,0xa05000000000000000a0f090402000000000a04090c0702000004020e090206070200090e04100c060002020007080b100c0501000000020406090b0501000000000003030407020000000000000000020200000000000000000000000000⟩
def a192 : Packed := ⟨(-2151,-1586),.east,0xa05000000000000000a0f090502000000000a04090d0802000004020e090307070200090f05100d0700020200070a0d120e06020000000407080b0e080200000002020406090b040000000000000303040400000000000000000000000000⟩
def a256 : Packed := ⟨(-2151,-1590),.west,0xa05000000000000000a0f0a0502000000000a040a0f0904020004020e0a04090c0702090f05100e0902060702070a0d12100c050002020407080b100c0400000002020406090b040000000000000303040400000000000000000000000000⟩
def a288 : Packed := ⟨(-2147,-1592),.west,0xa05000000000000000a0f0a0502000000000a040a0f0904020004020e0a04090c0702090f05100e0902060702070a0d12100c060002020407080b100c0501000002040607090b050100000002020405060702000000000000020202020000⟩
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
end TurmiteLean.Highways.Frontier.LLLLRLRRLRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRLRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRRLRLRLRRR.blank_if_entry
