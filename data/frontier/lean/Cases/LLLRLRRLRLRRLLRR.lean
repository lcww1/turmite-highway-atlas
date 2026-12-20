import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨789,-10,10,6⟩,0xffbfffffffffc37,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 752666712
def period : Nat := 122

def a0 : Packed := ⟨(790,-10),.north,0x20202020002020202000206050400020605040302070a0800020709060708060b0e000000000a0a0009070e⟩
def a64 : Packed := ⟨(796,-6),.north,0x20200000000030302020206040202000408050402070906060503080b080205090a0a0b08060d10000000000c0c00090910⟩
def a122 : Packed := ⟨(791,-9),.north,0x20202020002020202000206050403020605040302070a0806020709060708060b0e090205090a0a0c09070e10000000000c0c000a0a10⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a122 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a122 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a122 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLLRR.blank_if_entry
