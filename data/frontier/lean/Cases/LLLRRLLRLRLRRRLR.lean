import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLRLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-442,1984,8,6⟩,0x3f7f7f7fff3f,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.right,.right,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 40549637194
def period : Nat := 138

def a0 : Packed := ⟨(-435,1985),.north,0x101030300000102050a0a03000005090f010a0300060d04050f0b050000000802010e0500⟩
def a64 : Packed := ⟨(-439,1987),.south,0x10101010000000204080701000103070d0f070100060a11050e0601070e0406120f070000000802020f0500⟩
def a128 : Packed := ⟨(-437,1985),.south,0x101030300010102050a0a03000205090f110a0300060c13050f0b05070e040612110e050000080202100903⟩
def a138 : Packed := ⟨(-436,1986),.north,0x101030300010102050a0a03000205090f110a0300060d14050f0b05070f070812110e050000090302100903⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a138 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a138 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a138 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLRLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRLRRRLR.blank_if_entry
