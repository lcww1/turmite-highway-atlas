import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLRRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-838,-188,6,6⟩,0xfff7fffb8,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 2548552105
def period : Nat := 102

def a0 : Packed := ⟨(-833,-188),.west,0x101010101000005050501000a0d0d06000002040f050000090309000000⟩
def a64 : Packed := ⟨(-837,-186),.west,0x1030303030000070a0b04000b0f110e04000408120903000a050b000000⟩
def a102 : Packed := ⟨(-834,-187),.west,0x10101010101020505050501000a0d0d06000c12140f05000509130903000a050b000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a102 38 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a102 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a102 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLRRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRRRLRLR.blank_if_entry
