import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1814,1059,9,8⟩,0xffffffffffffc7e1f,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.right,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 31125471331
def period : Nat := 180

def a0 : Packed := ⟨(-1806,1061),.west,0x70705040201010000020f0b08060401000007030f0b0905020000010f0d0b09050200000a0909080604010000000000040201010000000000000000000000⟩
def a64 : Packed := ⟨(-1812,1065),.west,0x202000000070705050504010000020f0d0b09060201000805110e0b0604010003120e0c0a060401000b0a0a090805020100000000050402010000000000000101000000⟩
def a128 : Packed := ⟨(-1812,1061),.east,0x202000000070706060504020101020f0e0d0a080604010805110f0d0a09050203120e0c0b0a0905020b0a0a090807050401000000050402010101000000000101000000⟩
def a180 : Packed := ⟨(-1808,1061),.west,0x2020000000808070705040201010313120f0b08060401080817130f0b0905020313110f0d0b0905020b0b0a090908060401000000050504020101000000000202000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRRR.blank_if_entry
