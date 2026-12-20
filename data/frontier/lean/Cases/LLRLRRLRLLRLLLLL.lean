import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-55,430,12,9⟩,0xffffffffffffffeff0fe0fe0360,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 174818923
def period : Nat := 224

def a0 : Packed := ⟨(-50,431),.east,0x2020101000000000000000104070403000000000202020506080800000000000205040600000000000002020205060000000000000002050607070000000000000002050009090000000000⟩
def a64 : Packed := ⟨(-52,437),.west,0x20100000000000000000000020402010100000002020101020507040300000002050303060608080000020202050604060000000000020506070706000000000000000408090908000000000000000306000a0a0000000000⟩
def a128 : Packed := ⟨(-50,435),.east,0x2020101020200000000000104070403050200000000000103060705040200000002020102040709050400000002050303070709090000020202050604060000000000020506070706000000000000000408090908000000000000000306000a0a0000000000⟩
def a192 : Packed := ⟨(-46,435),.east,0x20201010202000000000001040704030502000001010001030607050402000001040202050507090504020202050604060907090900020506070706050700000000020507090908070000000000020204080a0a08000000000000000306000a0a0000000000⟩
def a224 : Packed := ⟨(-48,433),.east,0x20201010202000000000001040704030502000002020205060808050402000002050406090708090504020202050605070907090900020506070707050700000000020507090908070000000000020204080a0a08000000000000000306000a0a0000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLLLLL.blank_if_entry
