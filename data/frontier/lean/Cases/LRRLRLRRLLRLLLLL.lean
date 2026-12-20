import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨635,514,8,9⟩,0xffffffff7ffff73f18,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 672536183
def period : Nat := 160

def a0 : Packed := ⟨(642,517),.west,0x101010100000505030303010000000a04040301000009090704030100000a0706040001000000000302040300000000000305000000⟩
def a64 : Packed := ⟨(640,519),.east,0x102020101010000010504020301000506050604020100000c0706040201000a0c0b05030201000b0908050002010000000403050400000000000406000000⟩
def a128 : Packed := ⟨(636,517),.east,0x101000001010101010304040202030101020808030302010607060807030201000d0807060302010a0c0c06030202020b0908050003040200000403050502010000000406000000⟩
def a160 : Packed := ⟨(640,519),.west,0x101000001010101010305050303030101030a0a04040301060a090907040301000f0a07060403010a0c0c06030204030b0908050003050300000403050502010000000406000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a160 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a160 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a160 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRLLLLL.blank_if_entry
