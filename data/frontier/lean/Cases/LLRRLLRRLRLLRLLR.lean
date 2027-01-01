import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRLRLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2656,899,11,8⟩,0xfe3fc7f8ff3fe7fbf8300,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 75285028664
def period : Nat := 240

def a0 : Packed := ⟨(-2646,900),.north,0x1020201010000000000000504050602010000000005080e0f08040100000000090d08020604010000050a050c040a040000000000020f0000000000000000⟩
def a64 : Packed := ⟨(-2654,902),.north,0x10101010101000000000002040406060201000000000505080b07040100000005080f1109050301000000090f0a020604020100060b060e050a04000000000003100000000000000000⟩
def a128 : Packed := ⟨(-2652,904),.north,0x101010101010000000001020403030401000000000204060a0a050200000000050509120d050200000005080f140e080401000000090f0a040804020100060b060e050a04000000000003100000000000000000⟩
def a192 : Packed := ⟨(-2652,902),.south,0x101020201010000000001020504050602010000000205080e0f08040100000005070c1812060401000005081117110a0402010000090f0b050905020100060b060e050a04000000000003100000000000000000⟩
def a240 : Packed := ⟨(-2648,902),.north,0x101020201010000000001020504050602010000000205080e0f08040100000006090d18120604010000050a151c140a04020100000b120f0c0d05020100060b0710070d06000000000003100000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRLRLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLRLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLRLLRLLR.blank_if_entry
