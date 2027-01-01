import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1444,-1878,8,8⟩,0x3f7fffffffffffff,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 49338638293
def period : Nat := 174

def a0 : Packed := ⟨(-1437,-1874),.west,0x3000b070200000b0c0f0b070200020e0708090402000f0d0703020200000c0a040000000000070702000000000002020200000000000000000000000000⟩
def a64 : Packed := ⟨(-1443,-1874),.west,0x4010b070200000d0e100c09040004120a090c09040011110b04040601000c0c080200010100070704020000000002020200000000000000000000000000⟩
def a128 : Packed := ⟨(-1439,-1876),.west,0x4010d090402000d0e13100b070204120b0c0f0b070211110c06080904020c0c080503020200070805030000000002030300000000000000000000000000⟩
def a174 : Packed := ⟨(-1438,-1875),.west,0x4010d090402000d0e13100b070204120b0c0f0b070211120e07080904020d0f0d0703020200080c0a040000000004070702000000000202020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a174 46 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a174 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a174 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLLLRRR.blank_if_entry
