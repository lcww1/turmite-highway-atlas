import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRRRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-521,-66,11,9⟩,0x7f3fe7fffffff7fcdd91c018,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.right,.right,.right,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 163626427
def period : Nat := 184

def a0 : Packed := ⟨(-512,-65),.west,0x202000002020000000000020605050602000000030302050909050200000004080706090604020000000408000f09050000000000080000000703000000000000000000000000000000⟩
def a64 : Packed := ⟨(-518,-63),.west,0x202020200000000030301030606020002020204070606080502000206050305090a060402000005090706090705030000000509000f09050000000000090000000703000000000000000000000000000000⟩
def a128 : Packed := ⟨(-516,-59),.east,0x4040403000000000303020508080300020202040807060805020002060503080c0b070402000005090709110c0603000000050900100f0a0000000000090000000806020000000000000000000202000000⟩
def a184 : Packed := ⟨(-514,-63),.west,0x2020000020200000000000206050506020000000303020509090502020202040807060906040202060604080e0f0905030000050a080a1410070300000005090011100a0000000000090000000806020000000000000000000202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLRRRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRRRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRRRRLLRL.blank_if_entry
