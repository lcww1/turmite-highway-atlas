import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRRRRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1623,-677,6,8⟩,0x1063ffffffff,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 37442259557
def period : Nat := 142

def a0 : Packed := ⟨(-1621,-670),.west,0x20000000000040100000000080100070e050a03000a0101080300050505050100010101010100000000000000⟩
def a64 : Packed := ⟨(-1621,-674),.west,0x30000000000050200000000090301070f060c06010a02070e070205070c0c0502010303030300000000000000⟩
def a128 : Packed := ⟨(-1621,-674),.east,0x300000000000502000000000a04010811080f08010c060c130a03060a10100803020505050501010101010101⟩
def a142 : Packed := ⟨(-1622,-671),.west,0x300000000000602000000010b040108120a1008010c070e150a03060a11110803020505050501010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a142 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a142 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a142 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRRRRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRRRRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRRRRLLLLR.blank_if_entry
