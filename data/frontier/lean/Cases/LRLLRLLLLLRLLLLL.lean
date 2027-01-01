import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1915,1511,9,10⟩,0x181f8ff7fffdfcfc7e3f1f0,⟨[.left,.right,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 12551949974
def period : Nat := 260

def a0 : Packed := ⟨(1915,1517),.south,0x200000000000000000205070c00000000000102070f04010000000104050a0d0b08000001020202070800000000000104050000000000000103000000000000000001000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1921,1519),.north,0x200000000000000000306070c00000000010303070f050200000102050b100e0c09000104050808080800000102020205060000000000010405000000000000010202000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1917,1517),.north,0x103000000000000000207080a0f000000000205080d13070200000102081014100c09000104050a0d0b0800000102020207080000000000010405000000000000010202000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(1921,1515),.north,0x103000000000000000207080a0f000000000205080d13070200000102081015120d090001050b100e0c0900010304080808080000010202020506000000000001040503000000000001030301000000000000010100000000⟩
def a256 : Packed := ⟨(1919,1515),.north,0x103000000000000010307080a0f0000000207080a0f130702000205070c1317120d090102070f14100c09000104050a0c0a080000010202020708000000000001040503000000000001030301000000000000010100000000⟩
def a260 : Packed := ⟨(1917,1515),.south,0x103000000000000010307080a0f0000000207080a0f130702000205070c1317120d090102070f14110d09000104050a0d0b080000010202020708000000000001040503000000000001030301000000000000010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLLLRLLLLL.blank_if_entry
