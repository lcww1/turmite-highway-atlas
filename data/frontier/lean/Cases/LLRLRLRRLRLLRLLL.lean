import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRRLRLLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-632,206,7,10⟩,0x1ffffffffffbe38783,⟨[.left,.left,.right,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 347042903
def period : Nat := 200

def a0 : Packed := ⟨(-626,209),.west,0x2020200000000080602000000000d0602020200000b04040502000006000503010000000000030100000000000400000000000000000000⟩
def a64 : Packed := ⟨(-632,207),.west,0x202000000030405020000000a0803010202000e0702030502000c05040504020007000504050300000000050704000000000503030000000000000000⟩
def a128 : Packed := ⟨(-628,213),.west,0x2030302000000060a07020000000f100702020200120d05040502000c06050504020007000605050300000000060804000000000504050200000000000202⟩
def a192 : Packed := ⟨(-628,213),.east,0x2020202000002060806020000060d0c060202020f120a04040502120d06050503010c06050605030107000605060400000000060804000000000504050200000000000202⟩
def a200 : Packed := ⟨(-628,211),.west,0x2020202000002060806020000060d0d060202020f130b04040502130f06050503010d07050605030107000605060400000000060804000000000504050200000000000202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a200 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a200 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a200 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRRLRLLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRLLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRLLRLLL.blank_if_entry
