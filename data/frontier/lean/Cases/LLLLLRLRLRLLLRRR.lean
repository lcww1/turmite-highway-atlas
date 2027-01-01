import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRLRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨542,1170,8,8⟩,0xfcfefffffefc7820,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 11728572213
def period : Nat := 130

def a0 : Packed := ⟨(547,1170),.east,0x202040402020000020909090905030002090e0b0f0d060002050b02020300000003070f060000000001070a0000000000010000000000⟩
def a64 : Packed := ⟨(545,1174),.east,0x202020200000000020807060503030002080d090b0b060402050a0e0c110e070003060b02030400000004080f060000000002080a0000000000020000000000⟩
def a128 : Packed := ⟨(547,1172),.west,0x202040402020000020909090905030002090e0b0f0d060402050b1212130e070003070f060404000001060a10070000000103090b0000000000020000000000⟩
def a130 : Packed := ⟨(548,1171),.east,0x202040402020000020909090905030002090e0b0f0d060402050b1212130e070003070f060404000001070a10070000000104090b0000000000020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a130 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a130 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a130 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRLRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLRLLLRRR.blank_if_entry
