import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-354,-118,8,10⟩,0xf0787c7e3f7f7f7f7f3f,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 176474126
def period : Nat := 180

def a0 : Packed := ⟨(-347,-109),.south,0xe0c050100000000000d080201000000000d090502010000000d0a0604010000000009060401000000060605020100000004040201000000000101010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-349,-115),.north,0xf0d050100000000000e0a0301000000000e0b0602010000000e0b070502010000000b080604010000060708060401000004050605020100000204040201000000010101010000000000000000000000⟩
def a128 : Packed := ⟨(-353,-113),.north,0xf0e060100000000000f0c0401000000000e0e0a03010000000e0e0b0602010000000e0b070501000007090b080603000005060708050200000204050504010000010102020101000000000000000000⟩
def a180 : Packed := ⟨(-349,-111),.south,0xf0e070200000000000f0e0702000000000e0e0c05010000000e0e0d0802010000000e0d090502010007090d0a0604010005070909060401000205060605020100010204040201000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLLLRRL.blank_if_entry
