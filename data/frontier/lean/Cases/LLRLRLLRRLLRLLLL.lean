import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-116,-1624,9,11⟩,0x787c1f0f9fdffffffffffe7f,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 6876980350
def period : Nat := 272

def a0 : Packed := ⟨(-111,-1615),.north,0x6010000000000000c0804020000000000000907030000000000000b070300000000010c0b09030000000c0b0b0907030000060807070704020000010407050405020000000203030202020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-109,-1619),.north,0x7020202000000000d0905050200000000000908040000000000000c090400000000010c0c0b040000000c0b0b0908040000070907080804030100020508070505030100020504040303050200020200000101020200000000000000000000⟩
def a128 : Packed := ⟨(-115,-1621),.south,0x7020202000000000d0905050200000000000a0a050000000000000d0c0602020000020d0d0c070502000d0c0c0b0b090502070907080907070502020508070505040200020504040303050200020200000101020200000000000000000000⟩
def a192 : Packed := ⟨(-111,-1623),.south,0x7020202000000000d0905050200000000000a0a050000000000000d0c0602020000020d0d0c070502000d0c0c0c0c090502070907090b09080502020509090707050301020505070705050301020200030705040502000000020303020202⟩
def a256 : Packed := ⟨(-115,-1619),.north,0x7020202000000000d0905050200000000000a0a050000000000000d0c0602020000020d0d0c070502000e0d0e0e0d0a0502070a090d110c0b090302050a0c0b0b090703020506080707070402020201040705040502000000020303020202⟩
def a272 : Packed := ⟨(-113,-1617),.north,0x7020202000000000d0905050200000000000a0a060100000000000d0c0804020000020d0d0d090703000e0d0e0e0d0b0703070a090d110c0b090302050a0c0b0b090703020506080707070402020201040705040502000000020303020202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a272 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a272 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a272 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRRLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLLRLLLL.blank_if_entry
