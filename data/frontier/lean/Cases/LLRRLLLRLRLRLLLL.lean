import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRLRLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-633,-636,8,8⟩,0x63f3f7f7fffff7f,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 2836631309
def period : Nat := 256

def a0 : Packed := ⟨(-627,-632),.west,0x1000000000409040100000000040d06010000000c04010700000000070b0b04000000010202020200000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-631,-632),.west,0x2010000000409060401000000040f0a040100000d06050a01010000090e1008000000020404060601000001010101010100000000000000000000⟩
def a128 : Packed := ⟨(-629,-634),.east,0x201000000050b08050100000005130e060200000d07090e04020000090f130e040000020405090c04000001010203030200000000000000000000⟩
def a192 : Packed := ⟨(-633,-632),.west,0x201000000050b08050201000005130e070401000d07090e05040000090f130e0703000204050a110d0400010102060a0a04000000000202020200⟩
def a256 : Packed := ⟨(-629,-634),.west,0x201000000050c0a0602010000051512090401000d070b1409040100090f15140d06010204060c14110700010204070b0b04000001010202020200⟩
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
end TurmiteLean.Highways.Frontier.LLRRLLLRLRLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLRLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLRLRLLLL.blank_if_entry
