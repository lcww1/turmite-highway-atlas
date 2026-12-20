import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRRRRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-292,-284,8,9⟩,0xc0f0feff7f3f7f7f3f,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 335878068
def period : Nat := 236

def a0 : Packed := ⟨(-286,-276),.south,0x80e0000000000000d070c0500000000030a020905010000090007000501000000080e0e050100000000040405010000000101010101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-286,-278),.north,0x90f0000000000000e080c0500000000040c0309050100000a03090007030000000910140c0300000000070c0c030000000103030303000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-288,-280),.south,0x90f0000000000000e090e0600000000040e070d070201000a030b050b05010000091017100501000000080e0e050100000205040405010000010101010101000000000000000000⟩
def a192 : Packed := ⟨(-290,-282),.south,0x90f0000000000000e090e0600000000040e070d070201000a040d060b050100000a131a1107030000000910150d0300000205070c0c030000010103030303000000000000000000⟩
def a236 : Packed := ⟨(-288,-278),.south,0x90f0000000000000e090f0700000000040e080e070201000a040d070c050201000a131a120905010000091017100501000205080e0e050100010205040405010000010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLRRRRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRRRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRRRLRLL.blank_if_entry
