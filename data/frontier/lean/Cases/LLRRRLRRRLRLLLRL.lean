import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRRLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1541,136,6,8⟩,0x63fffeffffbe,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 7116351816
def period : Nat := 110

def a0 : Packed := ⟨(1542,142),.south,0x10000000000020c080900020a06080000030e040f000003090b0906000205060402000002020100000000000000⟩
def a64 : Packed := ⟨(1544,140),.north,0x10000000000020c090a00020b07090101061207100001080f0e0b07010609080603010305040200000101010100⟩
def a110 : Packed := ⟨(1543,141),.south,0x1020000000001040d090a00020c080901020a16081000030e140f0b0703090b090603020506040200000202010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a110 46 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a110 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a110 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRRLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRRLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRRLRLLLRL.blank_if_entry
