import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-483,421,9,9⟩,0x7f7ffffffffffff83e03,⟨[.left,.left,.right,.left,.right,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 445946114
def period : Nat := 176

def a0 : Packed := ⟨(-477,423),.north,0x20200000000000304050200000000000a08030102020000000c07020305020000000a0504050402000000000000000503000000000000000000000000⟩
def a64 : Packed := ⟨(-481,423),.south,0x20200000000020304050200000000060a080301020200000b0c070203050200000d0a050405030100000b0705050402000000000000000503000000000000000000000000⟩
def a128 : Packed := ⟨(-481,427),.north,0x20200000000020304050200000002060a080301010100060b0c0702030401000b0d0a0504050200000d0b070505030100000b0705060503010000000000000604000000000000000000000000⟩
def a176 : Packed := ⟨(-479,425),.north,0x20200000000020304050200000002060a080301020200060b0c0702030502000b0d0a0504050402000d0b070506050503000b0705060506080400000000000605040502000000000000000202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a176 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a176 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a176 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRRLRRLRLRL.blank_if_entry
