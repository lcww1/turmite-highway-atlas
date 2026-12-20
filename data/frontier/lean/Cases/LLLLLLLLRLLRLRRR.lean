import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLLLRLLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-473,236,10,9⟩,0x3f1fcff7ffffffc7e0f018,⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 686326490
def period : Nat := 388

def a0 : Packed := ⟨(-465,239),.north,0x40404040000000303080c0f0f04000005080c0206070e0400000a0e040e0f010a04000000000005060d070000000000000000080000000000000000000400000000⟩
def a64 : Packed := ⟨(-469,243),.north,0x2020000000000000005080b080000000505080e1214080000060a0e030b0c0e0400000b0f040f13040a04000000000005060d070000000000000000080000000000000000000400000000⟩
def a128 : Packed := ⟨(-467,241),.south,0x3030303000000020205090e0d03000005070a0f14170d0300060a0e040e0f100803000b0f040f15060b05000000000005060d070000000000000000080000000000000000000400000000⟩
def a192 : Packed := ⟨(-469,237),.south,0x40404040000000303080c0f0f04000005080c1216170e0400060a0e040e0f100904000b0f040f15070d0600000000000507100c03000000000000010c0603000000000000000703000000⟩
def a256 : Packed := ⟨(-471,243),.north,0x50507070000000505080e1213070000060a0e131b1c0e0400060b0f040f13130904000b0f051015070d0600000000000609110c03000000000000030f0703000000000000000804000000⟩
def a320 : Packed := ⟨(-471,241),.north,0x3030303000000000005090e0d0300000505080f14170d0300060a0e131d1e0f0803060b0f040f14140a05000b0f051015070d0600000000000609110c03000000000000030f0703000000000000000804000000⟩
def a384 : Packed := ⟨(-469,239),.north,0x40404040000000303080c0f0f04000005080c1216170e0400060a0e141e1f110a04060b0f040f15160d07000b0f05101508100800000000000609130f04000000000000030f0804000000000000000804000000⟩
def a388 : Packed := ⟨(-467,241),.north,0x40404040000000303080c0f0f04000005080c1216170e0400060a0e141e1f110a04060b0f051015160d07000b0f05101609100800000000000609130f04000000000000030f0804000000000000000804000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a388 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a388 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a388 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLLLRLLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLLRLLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLLLRLLRLRRR.blank_if_entry
