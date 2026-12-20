import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-363,1,12,12⟩,0x3ff7ffffffff7ff1ff1ff1ff1fe1fc1f8030,⟨[.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 229346193
def period : Nat := 312

def a0 : Packed := ⟨(-355,2),.west,0x202020202020202000002030507070707070702000000090a0a0a0a0a0a060200000000000c0b0a0a06040200000000000d0b0a0605030000000000000c0a060605010000000000000c08060603010000000000000a09080402000000000000000b0b07030000000000000000000000010000000000⟩
def a64 : Packed := ⟨(-355,10),.east,0x101030304040404040300000305080a0909090909030000000a0c0c0c0b0a0a060200000000000d0d0b0a06040200000000000e0c0a0605030000000000000c0b070605010000000000000c09080703010000000000000b0b0a0502000000000000000c0c08030000000000000000000000010000000000⟩
def a128 : Packed := ⟨(-359,10),.west,0x20202020202010101010001030708080707060605010003050a0e0c0a0a0a0a050100000a0c0d0d0b0a0a060301000000000d0d0b0a06040200000000000e0c0a0605030000000000000c0b070605010000000000000c09080703010000000000000b0b0a0502000000000000000c0c08030000000000000000000000010000000000⟩
def a192 : Packed := ⟨(-357,8),.west,0x20202020202020202020001030708080707070707020003050a0e0c0a0a0a0a060200000a0c0d0e0b0a0a060402000000000d0e0c0a06050300000000000e0c0b0706050100000000000e0e090807030100000000000e0c0b0a05020000000000000b0b0c0803000000000000000c0c09050100000000000000000000020100000000⟩
def a256 : Packed := ⟨(-355,10),.east,0x101010101010101000202020406060606060501010307080a0a0a0a0a0a050103050a0e0d0c0b0a0a060301000a0c0d0e0d0b0a060402000000000d0e0c0a06050300000000000e0c0b0706050100000000000e0e090807030100000000000e0c0b0a05020000000000000b0b0c0803000000000000000c0c09050100000000000000000000020100000000⟩
def a312 : Packed := ⟨(-357,4),.west,0x202020202020202000202030507070707070702010307090a0a0a0a0a0a060203050a0e0d0c0b0a0a060402000a0c0d0e0d0b0a060503000000000d0e0c0a06060501000000000e0c0c0806060301000000000e0f0a0908040200000000000f0e0b0b07030000000000000c0c0c0905010000000000000c0c09050201000000000000000000020100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a312 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a312 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a312 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLLRL.blank_if_entry
