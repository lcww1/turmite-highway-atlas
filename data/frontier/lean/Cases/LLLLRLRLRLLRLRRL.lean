import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLRLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2213,-1083,7,7⟩,0x183e7cfdfbfff,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 56973908028
def period : Nat := 126

def a0 : Packed := ⟨(2214,-1080),.south,0x2000000000000040b0b070000000405020b0000000000060f0f00000002070909000000020203030200000000000000⟩
def a64 : Packed := ⟨(2216,-1080),.north,0x204000000000002070d0c070000020707040c0000020200081210000000040d0e0a000000040808040200000002020000⟩
def a126 : Packed := ⟨(2215,-1081),.south,0x20400000000000208100f080000040b0b070d00000405020b1410000000060f0f0b000002070909070400020203030202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a126 62 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a126 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a126 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLRLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLRLLRLRRL.blank_if_entry
