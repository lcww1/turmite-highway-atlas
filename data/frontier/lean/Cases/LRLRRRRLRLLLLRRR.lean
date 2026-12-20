import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRRLRLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-384,421,10,8⟩,0x1fcff3fdfffffff3fc3e,⟨[.left,.right,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 537985533
def period : Nat := 260

def a0 : Packed := ⟨(-377,422),.west,0x1010100000000000005050404010000000003090e09080701000000080c000f0e070100000000000e0300070100000000000000080603010000⟩
def a64 : Packed := ⟨(-377,424),.west,0x101000000000000000002030100000000010102010304010000050506070304040100030a100c0a0a04010000080d03110e080200000000000f0401080200000000000000090703010000⟩
def a128 : Packed := ⟨(-383,424),.west,0x1010000000000000001030301000000000101050403040100000505070a0706040100030a110e0d0e08030000080d0412100b0402020100000f0401090403030100000000090705040100⟩
def a192 : Packed := ⟨(-381,426),.east,0x101010100000000000105050303010000000003090d06030501000005060b0f0a08050100030a110e0d0f0c060100080d0412100b0605030100000f0401090403030100000000090705040100⟩
def a256 : Packed := ⟨(-377,424),.east,0x101010100000000000105050404010000000003090e09080701000006080c100f0e070100040c15120e1310070100090e0615110c0806030100000f0401090403030100000000090705040100⟩
def a260 : Packed := ⟨(-379,424),.west,0x101010100000000000105050404010000000003090e09080701000006080c100f0e070100040c16130e1310070100090e0716110c0806030100000f0401090403030100000000090705040100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRRLRLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRLRLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRRLRLLLLRRR.blank_if_entry
