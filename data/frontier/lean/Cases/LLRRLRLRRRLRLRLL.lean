import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRRRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-13,-569,9,11⟩,0x307c7f3fffbfdfeffffffdfc,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(3,-3)⟩
def clock : Nat := 552339610
def period : Nat := 358

def a0 : Packed := ⟨(-11,-559),.south,0x2060000000000000002060900000000000204070b03000000020408090b0300000002050b0c0d000000000104080d0d00000000010204060600000000000101020201000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-9,-565),.south,0x3070000000000010103080a00000000010405090e0400000002050a0b0d0400000002050e0f0d0000000002050b100d00000000020306090700000000000204050402000000000002020101000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-11,-567),.south,0x3070000000000010103080a000000000104060a0e0400000002060e0f0e04000000020612140f0000000002060f150f0000000002070d0d0800000000010508070402000000010102020101000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-11,-563),.north,0x3070000000000010103080a000000010204060a0e0400000104070e0f0e040000010407131610000000010408121810000000010309100e080000000103070a080402000001040505040201000001010202010100000000000000000000⟩
def a256 : Packed := ⟨(-7,-567),.north,0x3070000000000010103080a000000010205070a0e04000001050910100e04000001050914181200000001050a131a1200000002040a13100800000002040a0d080402000001060907040201000002040504020100000000020201010000⟩
def a320 : Packed := ⟨(-9,-567),.south,0x3070000000000010103080a000000010205070a0e04000001050910100e04000001050914181200000103070b131a1200010207090b13100800010409090c0e080402010407090a08040201010204050504020100000101020201010000⟩
def a358 : Packed := ⟨(-8,-562),.south,0x3070000000000020304080a000000020407080a0e04000002060910100e04000002060914181200000204070b131a1200020408090b1310080002050b0c0d0e0804020104080d0d08040201010204060604020100000101020201010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a358 38 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a358 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a358 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRRRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRRRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRRRLRLRLL.blank_if_entry
