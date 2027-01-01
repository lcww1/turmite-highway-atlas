import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1893,-1849,8,11⟩,0x63efdff7f7f7f7fffffff,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 34885324768
def period : Nat := 256

def a0 : Packed := ⟨(-1888,-1840),.south,0x70603010000010d090705020000040f0a0804020000000f090704020000000b0a070402000000060807050300000004050505030000020202020201000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1888,-1844),.south,0x101000000080704030100010d090808040000040f0a0907040000000f0a0905030100000b0b090503010000070a09070400000006080808040000020304040403010000000000000101000000000000000000⟩
def a128 : Packed := ⟨(-1888,-1848),.south,0x101000000080704030100020e0a090804000005120e0b070400000013100b05030100000e110c0604010000080e0d0805010000060a0a08050100020305050504010000000001010101000000000000000000⟩
def a192 : Packed := ⟨(-1886,-1848),.north,0x101000000080704030100020e0a090804000005120e0b070401010014110d07040301000f140f080502010008100f0805020100060a0b09050201020406060705020100020303030303010101010101010101⟩
def a256 : Packed := ⟨(-1890,-1842),.south,0x101000000080704030100020e0a090905000005120e0b070603010014110d09070502000f140f0a0804020008100f0907040200060a0b0a070402030506060807050302040404050505030102020202020201⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLL.blank_if_entry
