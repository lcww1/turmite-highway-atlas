import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨3056,1960,15,8⟩,0xfff1fffbfff7ffffffff803e003c00,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 76624116267
def period : Nat := 212

def a0 : Packed := ⟨(3056,1963),.east,0x2030302000000000000000002020003070602000101020202000003060401050905040303040404000003070906000000000000000000000002060900000000000000000000000001050900000000000000000000⟩
def a64 : Packed := ⟨(3068,1961),.east,0x202000000000000000000000000000305030302020201010000000002030104080703030504040303000003070501060a06050505050505000003080a06000000000000000000000104090a00000000000000000000000103070a00000000000000000000⟩
def a128 : Packed := ⟨(3068,1963),.east,0x202000000000000000000000000000305020000000000000000000002030104070403020202010100000205070501060a07030305040403030205070a0602070a06050505050505000206090b07000000000000000000000105090a00000000000000000000000103070a00000000000000000000⟩
def a192 : Packed := ⟨(3060,1965),.west,0x203030200000000000000000202000307060200010100000000000306040105090504030302010100000307090602070b08030305040403030206090b0702070a060505050505050105090a0b070000000000000000000103070a0a00000000000000000000000103070a00000000000000000000⟩
def a212 : Packed := ⟨(3058,1965),.east,0x203030200000000000000000202000307060200010102020202000306040105090504030304040402000307090602070b08030305050503030206090b0702070a060505050505050105090a0b070000000000000000000103070a0a00000000000000000000000103070a00000000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLRRR.blank_if_entry
