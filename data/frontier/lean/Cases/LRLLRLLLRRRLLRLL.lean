import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLLRRRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨261,-499,9,12⟩,0x607e3f9ffff7fbfdfcfc7e3f1f0,⟨[.left,.right,.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 423129354
def period : Nat := 244

def a0 : Packed := ⟨(261,-491),.south,0x20000000000000000020506050000000000010203040700000000010202060d04000000010205090d0c00000001040506060700000001020202050600000000000104050000000000000103000000000000000001000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(267,-495),.south,0x20000000000000000020506050000000000010203040700000000010203070d050100000102060d120e0000000105090d0c0900000002040606070700000000010205060000000000010405000000000000010202000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(265,-493),.south,0x10300000000000000020708070600000000020506050508000000010203040710080100010203070d151100000102060a0e0d0900000104050707070700000102020205060000000000010405000000000000010202000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(269,-495),.north,0x10300000000000000020708070600000000020506050508000000010203040710080100010203070d151100000102060d120e0900000105090d0c090700000204060607070000010101020506000000000001040503000000000001030301000000000000010100000000⟩
def a244 : Packed := ⟨(263,-493),.south,0x103000000000000010307080706000000020708070605080000020506050508100801010203040710181100010202060d14100900010205090d0c090700010405060607070000010202020506000000000001040503000000000001030301000000000000010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLLRRRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLRRRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLRRRLLRLL.blank_if_entry
