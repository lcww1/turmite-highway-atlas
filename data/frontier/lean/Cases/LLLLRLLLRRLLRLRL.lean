import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLLRRLLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-85,-391,8,11⟩,0x80c0fe7e3f1f7f7f7f7f1f,⟨[.left,.left,.left,.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 150395387
def period : Nat := 256

def a0 : Packed := ⟨(-78,-381),.west,0xf00000000000000040f00000000000003030d070300000000010e090804000000000f0c0a0400000000000d090400000007090c090400000003050709040000000003030404000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-80,-389),.east,0x1000000000000000061100000000000004050e080404040000010f0a0909040000000f0c0a0501000000000d090501000007090c090501000003050709050100000003050609040000000002020404000000000000000000⟩
def a128 : Packed := ⟨(-84,-389),.east,0x1000000000000000061100000000000004050e08040404000001110c090904000000110f0b0501000000000f0b05010000080b0f0b0501000004090a0a06040300040906060a070300040402020404000000000000000000⟩
def a192 : Packed := ⟨(-84,-387),.east,0x1000000000000000061100000000000004050e08040404000001110c090904000000110f0b0703000000000f0c09080400080b100e0c09040004090b0e0d080300040906080c080300040402020404000000000000000000⟩
def a256 : Packed := ⟨(-80,-383),.west,0x1000000000000000061100000000000004060f09040404000002140f0a090400000013130d070300000000110e09080400080b110f0c0a040004090c0f0d090400040907090c090400040403050709040000000003030404⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLLRRLLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRRLLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRRLLRLRL.blank_if_entry
