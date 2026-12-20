import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨693,-880,12,7⟩,0x3cc7ffffffffffffffffc,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 427338726
def period : Nat := 288

def a0 : Packed := ⟨(693,-875),.south,0x2070d0e00000e0b0000000002070a090c0e0c080a0b000000030608090909080505000000030704040606070300000000030301010303030300000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(699,-875),.south,0x2070f1000000e0b0000000002080c0a0c0e0c080b0c00000104060809090a0a06050000010407060606090a0300000003070404060605040300000003030101030300000000000000000000000000000000⟩
def a128 : Packed := ⟨(699,-877),.north,0x3080f1000000e0b00000003080d0e0c0e0e0c080b0c0003080a090c0c090a0a06050000030608090907090a0300000003070405080705040300000003030101030300000000000000000000000000000000⟩
def a192 : Packed := ⟨(703,-877),.south,0x3080f1000000e0b00000003080d0e0c0e0e0c080b0c0004090a090c0c090a0a060500010406090b0a07090a0300000104070708090805040300000307040406060703000000000303010103030303000000⟩
def a256 : Packed := ⟨(695,-875),.north,0x3080f1000000e0b00000003080f100c0e0f0d080b0c02070d0e0c0e0e0b0b0b060502070a090c0e0c08090a0300000306080909090805040300000307040406060703000000000303010103030303000000⟩
def a288 : Packed := ⟨(695,-877),.south,0x3080f100000100d00000003080f100c0e0f0f0b0c0c02070d0e0c0e0e0b0c0c070602070a090c0e0c080a0b0401000306080909090805050703000307040406060703000303000303010103030303000000⟩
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
end TurmiteLean.Highways.Frontier.LLLRLLRLRLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLRLLLLL.blank_if_entry
