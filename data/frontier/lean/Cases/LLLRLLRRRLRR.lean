import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-272,356,7,9⟩,0x7fffffffffe7ce1c,⟨[.left,.left,.left,.right,.left,.left,.right,.right,.right,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 107097551
def period : Nat := 196

def a0 : Packed := ⟨(-266,359),.west,0x101030300000004040703000000090706030000000a0709080200000000010802000000000b0300000000000600000000⟩
def a64 : Packed := ⟨(-268,357),.east,0x3030303000002060807030000050709040100000a0806040100000b0709090300000000010903000000000c0803000000000704030000⟩
def a128 : Packed := ⟨(-268,363),.west,0x30300000000000307030303000003070807030000060809060300000a0a08090802000b080b0d0802000000030c04000000000e0a04000000000704030000⟩
def a192 : Packed := ⟨(-268,361),.east,0x30301010303000307040407030003070807060300060809070908020a0a080a0d08020b080b0f0b03000000030e06000000000e0a04000000000704030000⟩
def a196 : Packed := ⟨(-268,361),.west,0x3030101030300030704040703000308090706030006090a070908020a0a080a0d08020b080b0f0b03000000030e06000000000e0a04000000000704030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRRRLRR.blank_if_entry
