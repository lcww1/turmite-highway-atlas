import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRLRLLRRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1906,-596,10,10⟩,0xff3feffbffffffe3f0ff0fc3c,⟨[.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 19570907544
def period : Nat := 220

def a0 : Packed := ⟨(1908,-596),.north,0x1010000010000000001040401000203000001030306070301030000010201050d0a03000000000002060a010000000000000105070f0901000000000001050b010500000000000002070000⟩
def a64 : Packed := ⟨(1910,-592),.south,0x101000001000000000106060100020300000103050908030103000001030307110d03000000000104080f0500000000000001050a130b02000000000103080e030600000000010204080000⟩
def a128 : Packed := ⟨(1912,-588),.south,0x1010000010100000000010201000203010000000003040201030400000000020807020406040000010305090b090504000001030308131005000000000104080f0500000000000001050a130b02000000000103080e030600000000010204080000⟩
def a192 : Packed := ⟨(1910,-590),.south,0x1010000010100000001040401000203010001030306070301030400010201050c080204060400000204060e100a050400000103040d1811050000000001050a100500000000000001060b130b02000000000103080e030600000000010204080000⟩
def a220 : Packed := ⟨(1910,-594),.north,0x1010000010100000001040401000203010001030306070301030400010201050d0a03040604000002060a11110a050400000105070f1911050000000001050b110500000000000002070b130b02000000000204080e030600000000010204080000⟩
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
end TurmiteLean.Highways.Frontier.LRLRRRLRLLRRRLRR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLRLLRRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLRLLRRRLRR.blank_if_entry
