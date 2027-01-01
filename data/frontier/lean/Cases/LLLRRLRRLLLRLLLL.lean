import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRRLLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2449,-2,7,7⟩,0xffffffefbc30,⟨[.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 85832287278
def period : Nat := 158

def a0 : Packed := ⟨(-2443,-1),.north,0x1010303020200050909090802000608010f070200000e080c0402000e0c010600000000030700000000⟩
def a64 : Packed := ⟨(-2445,1),.south,0x1010101000002030606030200070f100e0a0200070d06130a0200000e090e0502000f0d020700000000040800000000⟩
def a128 : Packed := ⟨(-2449,1),.south,0x1010202010102050908060501071618110d040107120e170b0200000e0b100502000f0d020700000000040800000000⟩
def a158 : Packed := ⟨(-2444,0),.north,0x1010303020202050909090802071618110f070207120e180c0402000e0c110603000f0e030700000000040800000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a158 30 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a158 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a158 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRRLLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRLLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRLLLRLLLL.blank_if_entry
