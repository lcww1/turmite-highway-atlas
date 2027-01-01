import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2542,511,8,7⟩,0xffff7f7f7f7f70,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.right,.right,.right,.left,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 50842780135
def period : Nat := 118

def a0 : Packed := ⟨(-2536,511),.west,0x1010100000000000006030102020000000904070603020000090c0c080602000001000a0a07010000030b0a00000000⟩
def a64 : Packed := ⟨(-2538,515),.east,0x1010101010101000006030206050201000a060a0a070501000b100f090906010003030b0a08030100040c0b00000000⟩
def a118 : Packed := ⟨(-2537,512),.west,0x1010101000000000205060301020200000b090407060302000c090c0c080602000c11100a0a07010004030b0a08030100040c0b00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a118 54 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a118 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a118 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRRRRLL.blank_if_entry
