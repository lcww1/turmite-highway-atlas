import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-656,527,12,8⟩,0x7ff7ff7fffffffffffecec0e,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 826255181
def period : Nat := 252

def a0 : Packed := ⟨(-645,528),.west,0x50404040302010102020000060a080806040303050200000b0c0a0806050505030100000d0f0d0006060000030100000d0d00000000000004000000⟩
def a64 : Packed := ⟨(-655,532),.west,0x20202020101010000060606060504040303030000080d0b0a06040404050200000e100d0a060505050301000010130f0006060000030100000e0e00000000000004000000⟩
def a128 : Packed := ⟨(-649,530),.east,0x2020000000000000000000002050403020101020200060606070806040303050200080d0b0a07060505050402000e100d0a060606060505030010130f0006060000060703000e0e00000000000005030200⟩
def a192 : Packed := ⟨(-649,532),.east,0x2020203030201010202000002060607050403030502060607090907050505050301080d0c0c09060606060503010e100d0b070606060506040010130f0006060000060703000e0e00000000000005030200⟩
def a252 : Packed := ⟨(-647,530),.west,0x2020000000000000000000002050404040302010102020001060a080806040303050206080b0c0a08060505050301080e0d0f0d080606060503010e100d0d0b0806060506040010130f0007070000060703000e0e00000000000005030200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRRLLLRRL.blank_if_entry
