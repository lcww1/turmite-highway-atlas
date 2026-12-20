import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLRLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-84,-428,12,11⟩,0xc00e0ff8ff8ffe3ff3ff0ff0ff07f03f,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 219902116
def period : Nat := 252

def a0 : Packed := ⟨(-74,-420),.south,0x704000000000000000000000c070200000000000c0c0106020a040100000000050c02000e0d07020100000001050806090e0b0704010000000002050a0a0a0a05010000000001030606080a05010000000000000204070704010000000000000101020201010000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-76,-422),.north,0x704000000000000000000000c070200000000000d0e0206020a040100000000070f04010e0e08020100000002070b0b0f130e08040100000000040b110e0c0b05010000000001040706080a05010000000000000204070704010000000000000101020201010000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-80,-424),.south,0x704000000000000000000000c070200000000000d0e0206020a040100000000070f04010f0f08020100000002070b0c10140f08040100000000040b110e0d0d07020000000001040706080c09050200000000000205090807070300000000000103050303060300000000000001010101020200000000000000000000000000⟩
def a192 : Packed := ⟨(-80,-424),.north,0x704000000000000000000000c070200000000000d0e0206020a040100000000070f04010f0f08020100000002070b0c10140f08040100000000040b110e0d0d07020101000001040706080d0b0704010000000002050a0a0a0a05010000000001030606080a0501000000000001020407070401000000000000010102020101⟩
def a252 : Packed := ⟨(-76,-422),.south,0x805000000000000000000000d0a0400000000000d0e0408030c07040100000007100604110f0c070200000002080c0c1116120a040100000000050c12100e0d07020101000001050806090e0b0704010000000002050a0a0a0a05010000000001030606080a0501000000000001020407070401000000000000010102020101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLRLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRLRRLR.blank_if_entry
