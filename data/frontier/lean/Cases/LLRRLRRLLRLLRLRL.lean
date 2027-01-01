import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLLRLLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2469,-719,9,10⟩,0xfe7f3f9fdfeff7fbffffff,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left,.right,.left,.right,.left],by decide⟩,(-2,0)⟩
def clock : Nat := 60603363101
def period : Nat := 196

def a0 : Packed := ⟨(-2463,-710),.west,0x1000000000000000003010000000000000006020100000000000006040100000000000806050200000000000b0705040200000000000b0a080402000000010f0c09050200000c0a09070504010000030302020201010000⟩
def a64 : Packed := ⟨(-2465,-718),.west,0x2000000000000000004020101000000000007050401000000000007060301000000000908060301000000000c0a08050200000000010f0d08040200000004140e09050200000d0d0c090504010000040403030201010000⟩
def a128 : Packed := ⟨(-2465,-714),.east,0x2010100000000000005040201000000000008070501000000000008070402000000000909070302000000000c0c0a0502010100000111100905040100000414110e080502000d0d0c0a0907040200040403030202020000⟩
def a192 : Packed := ⟨(-2465,-712),.west,0x2010100000000000005040201000000000008080502010000000008080604010000000909080605020000000c0c0b0705040200000111100b0a080402000414110f0c0905020d0d0c0a0907050401040403030202020101⟩
def a196 : Packed := ⟨(-2465,-710),.west,0x2020100000000000005050301000000000008080602010000000008080604010000000909080605020000000c0c0b0705040200000111100b0a080402000414110f0c0905020d0d0c0a0907050401040403030202020101⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRRLLRLLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRLLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRLLRLRL.blank_if_entry
