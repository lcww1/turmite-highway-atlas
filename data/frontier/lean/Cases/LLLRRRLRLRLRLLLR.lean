import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨412,2864,11,11⟩,0x1fe3fe7feffffffffffcff8ff0f00c0,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 84441557771
def period : Nat := 268

def a0 : Packed := ⟨(412,2869),.east,0x30303030101000000000003080706050302000003030206090708080500000308060306090a0b0a000001070c0703060c0000000001040a0d070308000000000002050a0e0a06000000000000030600000000000000000001000000000000⟩
def a64 : Packed := ⟨(420,2871),.west,0x30303030101000001000003080707070402000104030206090a0b09060001050a0703060c0d0b0b000103090d0703080e0000000002050a0e0a0609000000000003060c110c07000000000001050700000000000000000102000000000000⟩
def a128 : Packed := ⟨(420,2871),.west,0x1010101010100000000000105050506040200000302010509090a0906030003070503060b0c0b0b080001070c0703070d0d0c0c0001040a0d0703080e0000000002050a0e0a0609000000000003060c110c07000000000001050700000000000000000102000000000000⟩
def a192 : Packed := ⟨(422,2871),.east,0x30302020101000000000003080606070402000004030206090a0b09060301050a0703060c0d0b0b080103090d0703080e0d0c0c0002050a0e0a06090e0000000003060c110c0709000000000105070c110c07000000000102050700000000000000000102000000000000⟩
def a256 : Packed := ⟨(416,2873),.east,0x30303030101000000000003080706040201000003030206090707070402000308060306090a0b09060301070c0703060c0d0b0b0801040a0d0703080e0d0c0c0002050a0e0a06090e0000000003060c110c0709000000000105070c110c07000000000102050700000000000000000102000000000000⟩
def a268 : Packed := ⟨(414,2871),.east,0x30303030101000000000003080706050302000003030206090708080503000308060306090a0b0a080301070c0703060c0d0c0c0801040a0d0703080e0d0c0c0002050a0e0a06090e0000000003060c110c0709000000000105070c110c07000000000102050700000000000000000102000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a268 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a268 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a268 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRLRLRLLLR.blank_if_entry
