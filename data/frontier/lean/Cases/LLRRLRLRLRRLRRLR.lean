import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRRLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨337,-74,6,8⟩,0xfbefbfffcf0c,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left,.right,.right,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 167225649
def period : Nat := 86

def a0 : Packed := ⟨(339,-74),.east,0x101010000010205060000010507090800020709080b0002060c00000001040a0000000002060000⟩
def a64 : Packed := ⟨(341,-70),.east,0x101010100010205060300010406090800010307080b0901030a0c090c0104090e00000102050b0000000002070000⟩
def a86 : Packed := ⟨(340,-73),.east,0x101010100010205060300010507090800020709080b0902060c0c090c01040a0f00000102060d0000000003080000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a86 22 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a86 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a86 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRRLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLRRLR.blank_if_entry
