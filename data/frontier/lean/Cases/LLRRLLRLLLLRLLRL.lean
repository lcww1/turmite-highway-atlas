import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1565,353,8,9⟩,0xfefffffefefefe7e1e,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 13150767683
def period : Nat := 280

def a0 : Packed := ⟨(1566,353),.east,0x1010100000000010205000000000102060a000000010206090c0000000104090e0e00000001040901060000000002060c0700⟩
def a64 : Packed := ⟨(1570,355),.west,0x1010101000000000105050200000101020709000000010506090c00000002070a0a0d00000103060a0f0e00000102040902070000000002060c0800⟩
def a128 : Packed := ⟨(1570,357),.east,0x1010101000000010205050200000102060a090000010207090c0d000001040a0f0f0f000001040912150f00000102060c03070000000002060c0800⟩
def a192 : Packed := ⟨(1570,357),.west,0x1010101000000000105050201000101020709050201020506090c09000104070a0a0d0d000104060a0f0f0f000102040912150f00000102060c03070000000002060c0800⟩
def a256 : Packed := ⟨(1568,355),.east,0x1010101000000010205050201000102060a090502010206090c0d09000104090e0e0e0d000104091115110f000102060c15180f00000102070e04070000000003070c0800⟩
def a280 : Packed := ⟨(1568,355),.east,0x1010101000000010205050201000102060a090502010206090c0d09000104090e0e0e0d000104091116120f000102060c171c1100000102071109090000000003090e0800⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLRLLRL.blank_if_entry
