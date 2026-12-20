import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLLRLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨422,-7,8,13⟩,0xf0f8fcfefffffefefe1e3e3e18,⟨[.left,.left,.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(4,4)⟩
def clock : Nat := 121800121
def period : Nat := 572

def a0 : Packed := ⟨(423,-6),.east,0x404020200000000040906050000000001050a000000000001050b0000000000030a000000000000030901000000000000050e000000000000050c000000000000000000⟩
def a64 : Packed := ⟨(425,2),.west,0x201000000000000020604020200000001050a070500000001050a0c0000000000060f1000000000000510040000000000040b020000000000000710000000000000050d000000000000000000⟩
def a128 : Packed := ⟨(425,0),.east,0x404030300000000040907060400000003070b0907000000030b0f0d00000000020c131000000000020710040000000000040b020000000000000710000000000000050d000000000000000000⟩
def a192 : Packed := ⟨(427,2),.east,0x504030300000001050a080604000001050a0c0907000002080f100d000000020710141000000000040b120400000000040a0d020000000004040710000000000000050d000000000000000000⟩
def a256 : Packed := ⟨(427,-6),.east,0x404020200000000040906050400000001050a090704000001050b0d09070000030a10100d000000030911141000000000050e140400000000050c10040000000106050912000000010201060d000000000000000000⟩
def a320 : Packed := ⟨(427,0),.east,0x404020200000000040906050400000001050a090704000001090e0d09070000040e13100d000000040b121410000000000710140400000000080f1004000000040c090a12000000040806070d000000000303000000⟩
def a384 : Packed := ⟨(425,2),.east,0x404030300000000040907050300000001050a070604000001050a0c0907040000060f100d09070000051014100d000000040b121410000000000710140400000000080f1004000000040c090a12000000040806070d000000000303000000⟩
def a448 : Packed := ⟨(427,0),.west,0x404030300000000040a080604000000040a0c0907040002070d0f0d09070402060d13100d09070003081014100d000000040b121410000000000710140400000000080f1004000000040c090a12000000040806070d000000000303000000⟩
def a512 : Packed := ⟨(425,4),.west,0x404020200000000040906050300000001050a080604000001050a0c0907040002080f100d09070402071014100d090700040b1214100d0000040a0d121410000004040710140400000000080f1004000000040c090a12000000040806070d000000000303000000⟩
def a572 : Packed := ⟨(427,-2),.east,0x404020200000000040906050400000001050a090704000001050b0d09070400030a10100d09070403091114100d090700050e1515100d0000050c12151410000004040a151705000000000a141405000000040d0b0b12000000040806070d000000000303000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a512 64 := Zone.leg (by decide +kernel)
theorem part512 : band.Leg a512 a572 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a572 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 (Zone.Leg.append part448 part512))))
theorem closes : band.checked a0 a572 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLLRLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRLRLLLRL.blank_if_entry
