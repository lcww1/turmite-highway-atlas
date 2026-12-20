import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-187,-659,8,7⟩,0x60f3ffffffffff,⟨[.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 469629968
def period : Nat := 152

def a0 : Packed := ⟨(-186,-654),.south,0x30000000000000003060000090a00000205090805060000020505050303000002020202010100000000000000000000000000000000⟩
def a64 : Packed := ⟨(-184,-656),.north,0x300000000000000040700000a0b000103060b0906070001040707080503000207070506040100020404020202000000010100000000⟩
def a128 : Packed := ⟨(-182,-654),.north,0x300000000000202040700000a0b020505060c0b070702040608090a0604020408080506050202050505030305020202020201010202⟩
def a152 : Packed := ⟨(-184,-656),.south,0x10400000000000205070700000a0b030807070d0b070703060809090a0604020509080506050202050505030305020202020201010202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a152 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a152 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a152 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRRR.blank_if_entry
