import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨374,-43,7,10⟩,0x3f7fffffffffff9f04,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 230473003
def period : Nat := 296

def a0 : Packed := ⟨(376,-43),.east,0x202010000000204060500000204090c0a000002060c0304000002060c020a000002060c0d00000001050a0d0000000000060000⟩
def a64 : Packed := ⟨(376,-39),.east,0x10101010000010204040200010207090705000104090e0d0a000104070d0504000104070d030a000104070d0e00000102050b0e0000000000070000⟩
def a128 : Packed := ⟨(378,-35),.west,0x10002020101000103040504020002050a0b08050002060b110f0a00010508100a070001050a10070d0001050a0f0e00000102060c0e0000000000070000⟩
def a192 : Packed := ⟨(376,-37),.east,0x10101010000010204040201010207090705020104090f0f0b050104070c16130a01020508120c070001050a10070d0001050a0f0e00000102060c0e0000000000070000⟩
def a256 : Packed := ⟨(376,-39),.west,0x202010100000204060502010204090c0a060202060c13140f0701050a0f19170c0102060a130d070001050b11070d0001050a0f0e00000102060c0e0000000000070000⟩
def a296 : Packed := ⟨(378,-41),.east,0x202010100000204060502010204090c0a060202060c13140f0702060c121a170c02060c0d140d0701050a0d11070d0102060c0f0e00000102060c0e0000000000070000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a296 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a296 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a296 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRRRLLLRLR.blank_if_entry
