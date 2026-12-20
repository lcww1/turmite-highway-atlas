import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨481,81,8,11⟩,0xffffffffffffffff0f0707,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left],by decide⟩,(0,4)⟩
def clock : Nat := 337102474
def period : Nat := 288

def a0 : Packed := ⟨(481,81),.north,0x101010101010000010405050401000001050a0a060200020609090908050200000000080a070200000000000a050200000000000c0602⟩
def a64 : Packed := ⟨(487,87),.north,0x202010100000000030604020101010003080805050401000205080b0a06020002070a0a0b090502000000000a0c080300000000000c080300000000000d0803⟩
def a128 : Packed := ⟨(487,85),.north,0x205050200000000040b0a0504040200040b0a070a08020003080a0c0c07020003090c0b0b090502000000000a0c080300000000000c080300000000000d0803⟩
def a192 : Packed := ⟨(485,89),.north,0x2020101000000000306040100000205080804010101040c0c0705050401040c0c080a08030103090c0d0d08030103090c0c0c0a0602000000000a0c080300000000000c080300000000000d0803⟩
def a256 : Packed := ⟨(481,87),.south,0x101010101010000010405050401000001050a0a0602000206090909070402040c0c0707080501040c0c080a08030103090c0d0d08030103090c0c0c0a0602000000000a0c080300000000000c080300000000000d0803⟩
def a288 : Packed := ⟨(481,85),.north,0x101010101010000010405050401000001050a0a0602000206090909080502040c0c07080a0702040c0c080b0a050203090c0d0f0c060203090c0c0e0d0803000000000a0c080300000000000c080300000000000d0803⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a288 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a288 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a288 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRRRL.blank_if_entry
