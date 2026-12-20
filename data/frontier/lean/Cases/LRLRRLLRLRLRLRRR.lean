import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLLRLRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨661,9,9,9⟩,0x1fefffffffffffff3f060,⟨[.left,.right,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 729190682
def period : Nat := 184

def a0 : Packed := ⟨(663,11),.north,0x1010000010000000105050202030000010405080805030000010404070c070300000002070b09000000000002080c000000000001030000000000⟩
def a64 : Packed := ⟨(667,11),.south,0x101000000000101000203010000000203020103040000000207060204050000010507090907040001040705090e080400010204080d0b000000000002090d000000000001030000000000⟩
def a128 : Packed := ⟨(663,15),.south,0x101000001010000010404010103030101030304040302030401020103080603050500000207080a0b080400010408070c100804010303040a0f0b0000010201030a0d000000000002040000000000⟩
def a184 : Packed := ⟨(665,13),.north,0x1010000010100000105050202030301010405080805030304010404070c070305050002070b090a0b08040002080c080c100804010304050a0f0b0000010201030a0d000000000002040000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRLLRLRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLRLRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLRLRLRLRRR.blank_if_entry
