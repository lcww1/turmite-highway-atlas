import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRRRLRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨267,-103,5,7⟩,0x7bdffffff,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 131525043
def period : Nat := 106

def a0 : Packed := ⟨(268,-97),.east,0x1050b000002080e000002080e020001050b0d000103050600000101010000000000⟩
def a64 : Packed := ⟨(270,-99),.east,0x103060c0001050b0f0002070e110302070c0f0e010407070601010202010000000000⟩
def a106 : Packed := ⟨(269,-98),.east,0x103060c0001050b100002080e120402080e121001050b0d0901030506040001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a106 42 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a106 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a106 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRRRLRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRRRLRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRRRLRLRLR.blank_if_entry
