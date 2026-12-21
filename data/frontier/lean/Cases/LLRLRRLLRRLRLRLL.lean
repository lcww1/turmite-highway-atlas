import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨239,1104,7,8⟩,0xfdffffef9f3e7c,⟨[.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1648127937
def period : Nat := 152

def a0 : Packed := ⟨(241,1104),.east,0x2020203030000020505060000000205090000000002050800000000010305000000000103060000⟩
def a64 : Packed := ⟨(241,1106),.west,0x202010100000104070403040301040707060700000205080b0000000206090900000002040506000000000103070000⟩
def a128 : Packed := ⟨(241,1110),.east,0x2020202020200020504040503000205080605050302050808060700010305090c00000103060a0b00000205050607000002020204070000⟩
def a152 : Packed := ⟨(243,1106),.east,0x20202030302000205050608050102050908070704020508090707000103050a0d00000103060b0b00000205050607000002020204070000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a152 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a152 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a152 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLRLL.blank_if_entry
