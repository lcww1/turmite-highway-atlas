import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-292,363,11,7⟩,0xffdff9ff3fefffe7980,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 132374372
def period : Nat := 196

def a0 : Packed := ⟨(-282,364),.north,0x102020101020200000000030404030305020000000c0705050505040200000c020906060000050300000000080600000000000000⟩
def a64 : Packed := ⟨(-290,368),.north,0x2020202010101010000000507040403030401000000090a04040405020000000d0c09050505040200000d030b08060000050300000000090700000000000000⟩
def a128 : Packed := ⟨(-292,366),.south,0x2020101020201010202000205030304040303050200000608040404040504020000090b05050505030201000d0c09060606050301000d030b08060000060400000000090700000000000000⟩
def a192 : Packed := ⟨(-284,366),.north,0x202010102020101020200020604030404030305020000080c0705050505040200000b1109060606050503000d0e0d080606050607030d030b09070000060503020000090700000000000000⟩
def a196 : Packed := ⟨(-284,366),.north,0x202010102020101020200020604030404030305020000080c0705050505040200000c1209060606050503000d0f0e080606050607030d030b09070000060503020000090700000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLLLLLR.blank_if_entry
