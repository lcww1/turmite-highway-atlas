import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLRRRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-27,-567,8,9⟩,0x60f8feffffff7f7f3f,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 755030127
def period : Nat := 264

def a0 : Packed := ⟨(-20,-561),.west,0x10b00000000000d080f0902000000030a010c070100000b0d020d0602000006070a0a040200000205040405010000000102020101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-26,-563),.west,0x20c00000000000e0a100902000000040b020c070201000b0d030e0805010006070a100a040100020505090a030100000204030304010000010101010101000000000000000000⟩
def a128 : Packed := ⟨(-24,-565),.east,0x20c00000000000e0a100a03000000040b030f090201000c0e05120b060100070a0e140d0502000207090b0d070200000205040608010000010102020101000000000000000000⟩
def a192 : Packed := ⟨(-26,-563),.west,0x20c00000000000e0a100a03000000040b030f090201000c0e05120c070201070a0e140e0a06010207090b110c0502000205060a0a040200010205040405010000010102020101⟩
def a256 : Packed := ⟨(-20,-563),.east,0x20c00000000000e0a100b04000000040e07110b0301000c110d180f090201070b131a110c070102080b0d120d0602000206070a0a040200010205040405010000010102020101⟩
def a264 : Packed := ⟨(-22,-563),.west,0x20c00000000000e0a100b04000000040e07110b0301000d120d180f090201090d131a110c070103090b0d120d0602000206070a0a040200010205040405010000010102020101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a264 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a264 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a264 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLRRRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLRRRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLRRRLLLLL.blank_if_entry
